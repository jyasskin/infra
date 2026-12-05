module

public import Bikeshed2Lean

/-!
# WHATWG Infra Primitive Types & Core Container Operations

Prelude primitive bindings for the WHATWG Infra Standard (`infra.bs`).
Contains ONLY Lean-native primitive type bindings, the `CodePoint` and `JSString`
representations (with `Bikeshed2Lean.CharLike` / `Bikeshed2Lean.StringLike` instances),
equality primitives, and axiomatic primitive container operations.
All algorithmic definitions, code-point/byte predicates, string algorithms,
singletons, namespaces, and derived list/set/map algorithms are compiled directly
from `infra.bs` into `Infra.Generated`.
-/

namespace Infra

@[expose] public section

/-! ## Equality Primitives (`#identity-and-equality`) -/

/-- Infra `#is` / `#identical-to` for value types. -/
def isIdentical {α : Type} [BEq α] (a b : α) : Bool :=
  a == b

/-- Infra `#equal` / `#equality` for types with `BEq`. -/
def isEqual {α : Type} [BEq α] (a b : α) : Bool :=
  a == b

/-! ## Numbers (`#numbers`) -/

/-- Infra `#128-bit-unsigned-integer` (Lean has no built-in fixed-width `UInt128`). -/
abbrev UInt128 := Nat

/-! ## Bytes & Byte Sequences (`#bytes`, `#byte-sequences`) -/

/-- Infra `#byte`. -/
abbrev Byte := UInt8

/-- Infra `#byte-value`: underlying natural number of a byte (`0..255`). -/
def byteValue (b : UInt8) : Nat :=
  b.toNat

/-- Infra `#byte-sequence` (`List UInt8` for proof ergonomics, with `ByteArray` interop). -/
abbrev ByteSequence := List UInt8

/-- Infra `#byte-sequence-length`. -/
@[simp] def byteSequenceLength (bs : ByteSequence) : Nat :=
  bs.length

/-- Zero-based byte lookup (returns `0` on out-of-bounds). -/
def byteSequenceAt (bs : ByteSequence) (i : Nat) : UInt8 :=
  bs[i]?.getD 0

/-- Convert a `ByteSequence` to Lean's `ByteArray`. -/
def byteSequenceToByteArray (bs : ByteSequence) : ByteArray :=
  ByteArray.mk bs.toArray

/-- Convert Lean's `ByteArray` to a `ByteSequence`. -/
def byteSequenceOfByteArray (ba : ByteArray) : ByteSequence :=
  ba.data.toList

/-! ## Code Units, Code Points, and JavaScript Strings (`#code-points`, `#strings`) -/

/-- Infra `#code-unit`: a 16-bit unsigned integer (UTF-16 code unit). -/
abbrev CodeUnit := UInt16

/-- Infra `#code-point`: a Unicode code point in `U+0000..U+10FFFF` (including surrogates).
    Defined as a nominal one-field structure wrapping `Fin 0x110000` with no modular
    wrap-around arithmetic instances. -/
structure CodePoint where
  val : Fin 0x110000
  deriving DecidableEq, Ord, Inhabited

instance : LT CodePoint where
  lt a b := a.val < b.val

instance : LE CodePoint where
  le a b := a.val ≤ b.val

instance : DecidableLT CodePoint :=
  fun a b => inferInstanceAs (Decidable (a.val < b.val))

instance : DecidableLE CodePoint :=
  fun a b => inferInstanceAs (Decidable (a.val ≤ b.val))

/-- Underlying natural number (`0..0x10FFFF`) of a `CodePoint`. -/
@[simp] def CodePoint.toNat (cp : CodePoint) : Nat :=
  cp.val.val

/-- Checked constructor from a natural number; returns `none` for `n ≥ 0x110000`
    (never wraps modularly). -/
def CodePoint.ofNat? (n : Nat) : Option CodePoint :=
  if h : n < 0x110000 then some ⟨⟨n, h⟩⟩ else none

/-- Total constructor from a natural number; out-of-range inputs (`n ≥ 0x110000`)
    map to `default` (`U+0000`) rather than wrapping modularly. -/
def CodePoint.ofNat (n : Nat) : CodePoint :=
  if h : n < 0x110000 then ⟨⟨n, h⟩⟩ else default

/-- Embed a Unicode scalar value (`Char`) into `CodePoint`. -/
def CodePoint.ofChar (c : Char) : CodePoint :=
  ⟨⟨c.toNat, by
    have h := c.valid
    cases h with
    | inl h1 => exact Nat.lt_trans h1 (by decide)
    | inr h2 => exact h2.2⟩⟩

/-- Convert a `CodePoint` to a `Char` if it is a scalar value; returns `none` for surrogates. -/
def CodePoint.toChar? (cp : CodePoint) : Option Char :=
  let n := cp.toNat
  if 0xD800 ≤ n && n ≤ 0xDFFF then none else some (Char.ofNat n)

/-- Convert a `CodePoint` to a `Char`, replacing surrogates (`U+D800..U+DFFF`) with `U+FFFD`. -/
def CodePoint.toChar (cp : CodePoint) : Char :=
  let n := cp.toNat
  if 0xD800 ≤ n && n ≤ 0xDFFF then Char.ofNat 0xFFFD else Char.ofNat n

/-- Encode a single `CodePoint` into 1 or 2 UTF-16 code units (preserving lone surrogates). -/
def CodePoint.toUTF16Units (cp : CodePoint) : List CodeUnit :=
  let n := cp.toNat
  if n ≤ 0xFFFF then
    [UInt16.ofNat n]
  else
    let off := n - 0x10000
    [UInt16.ofNat (0xD800 + off / 0x400), UInt16.ofNat (0xDC00 + off % 0x400)]

protected def codePointToHexString (n : Nat) : String :=
  let d := Bikeshed2Lean.upperHexDigitChar
  if n < 0x10000 then
    String.ofList [d ((n / 0x1000) % 16), d ((n / 0x100) % 16), d ((n / 0x10) % 16), d (n % 16)]
  else if n < 0x100000 then
    String.ofList [d ((n / 0x10000) % 16), d ((n / 0x1000) % 16), d ((n / 0x100) % 16), d ((n / 0x10) % 16), d (n % 16)]
  else
    String.ofList [d ((n / 0x100000) % 16), d ((n / 0x10000) % 16), d ((n / 0x1000) % 16), d ((n / 0x100) % 16), d ((n / 0x10) % 16), d (n % 16)]

instance : Repr CodePoint where
  reprPrec cp _ := Std.Format.text ("U+" ++ Infra.codePointToHexString cp.toNat)

instance : Coe Char CodePoint := ⟨CodePoint.ofChar⟩

instance : Bikeshed2Lean.CharLike CodePoint where
  toNat := CodePoint.toNat
  ofNat := CodePoint.ofNat
  ofChar := CodePoint.ofChar

@[simp] theorem CharLike.toNat_codePoint (cp : CodePoint) :
    Bikeshed2Lean.CharLike.toNat cp = cp.toNat := rfl

@[simp] theorem CharLike.ofNat_codePoint (n : Nat) :
    Bikeshed2Lean.CharLike.ofNat n = CodePoint.ofNat n := rfl

@[simp] theorem CharLike.ofChar_codePoint (c : Char) :
    Bikeshed2Lean.CharLike.ofChar c = CodePoint.ofChar c := rfl

/-- Infra `#code-point-value`: underlying natural number of a code point (polymorphic). -/
def codePointValue {C : Type} [Bikeshed2Lean.CharLike C] (c : C) : Nat :=
  Bikeshed2Lean.CharLike.toNat c

/-- Infra `#string` / `#javascript-string`: a sequence of UTF-16 `CodeUnit`s (`List UInt16`).
    Named `JSString` so it never shadows Lean's `_root_.String` (which models scalar value strings). -/
abbrev JSString := List CodeUnit

protected def JSString.toCodePointsAux : Option CodeUnit → JSString → List CodePoint
  | none, [] => []
  | some hi, [] =>
      [⟨⟨hi.toNat, by have := hi.toNat_lt; omega⟩⟩]
  | none, u :: rest =>
      let n := u.toNat
      if 0xD800 ≤ n && n ≤ 0xDBFF then
        JSString.toCodePointsAux (some u) rest
      else
        ⟨⟨n, by have := u.toNat_lt; omega⟩⟩ :: JSString.toCodePointsAux none rest
  | some hi, u :: rest =>
      let h := hi.toNat
      let l := u.toNat
      if _hpair : 0xD800 ≤ h ∧ h ≤ 0xDBFF ∧ 0xDC00 ≤ l ∧ l ≤ 0xDFFF then
        let cp := 0x10000 + ((h - 0xD800) * 0x400) + (l - 0xDC00)
        ⟨⟨cp, by omega⟩⟩ :: JSString.toCodePointsAux none rest
      else if 0xD800 ≤ l && l ≤ 0xDBFF then
        ⟨⟨h, by have := hi.toNat_lt; omega⟩⟩ :: JSString.toCodePointsAux (some u) rest
      else
        ⟨⟨h, by have := hi.toNat_lt; omega⟩⟩ ::
        ⟨⟨l, by have := u.toNat_lt; omega⟩⟩ ::
        JSString.toCodePointsAux none rest

/-- Interpret a `JSString` as a sequence of Unicode `CodePoint`s per ECMA-262
    `The String Type`: valid surrogate pairs `(0xD800..0xDBFF, 0xDC00..0xDFFF)` combine
    into their scalar value `U+10000..U+10FFFF`, while unpaired surrogates are preserved
    as surrogate `CodePoint`s. -/
def JSString.toCodePoints (s : JSString) : List CodePoint :=
  JSString.toCodePointsAux none s

/-- Encode a list of `CodePoint`s into a `JSString`.
    Round-trip invariants:
    - `JSString.ofCodePoints (JSString.toCodePoints s) = s` holds for all `s : JSString`.
    - `JSString.toCodePoints (JSString.ofCodePoints cs) = cs` holds iff `cs` contains no
      adjacent `(leading surrogate, trailing surrogate)` pair (which UTF-16 pairs into a
      single astral scalar value). -/
def JSString.ofCodePoints (cps : List CodePoint) : JSString :=
  cps.flatMap CodePoint.toUTF16Units

/-- Embed a scalar value string (`_root_.String`) into `JSString` via UTF-16 encoding. -/
def JSString.ofString (s : String) : JSString :=
  Bikeshed2Lean.utf16CodeUnits s

instance : Coe String JSString := ⟨JSString.ofString⟩

instance : Bikeshed2Lean.StringLike JSString CodePoint where
  toChars := JSString.toCodePoints
  ofChars := JSString.ofCodePoints
  empty := []
  push s c := s ++ c.toUTF16Units
  prepend c s := c.toUTF16Units ++ s
  intercalate := List.intercalate

@[simp] theorem StringLike.toChars_jsString (s : JSString) :
    Bikeshed2Lean.StringLike.toChars s = JSString.toCodePoints s := rfl

@[simp] theorem StringLike.ofChars_jsString (cs : List CodePoint) :
    Bikeshed2Lean.StringLike.ofChars cs = JSString.ofCodePoints cs := rfl

@[simp] theorem StringLike.empty_jsString :
    (Bikeshed2Lean.StringLike.empty : JSString) = [] := rfl

@[simp] theorem StringLike.push_jsString (s : JSString) (c : CodePoint) :
    Bikeshed2Lean.StringLike.push s c = s ++ c.toUTF16Units := rfl

@[simp] theorem StringLike.prepend_jsString (c : CodePoint) (s : JSString) :
    Bikeshed2Lean.StringLike.prepend c s = c.toUTF16Units ++ s := rfl

@[simp] theorem StringLike.intercalate_jsString (sep : JSString) (xs : List JSString) :
    Bikeshed2Lean.StringLike.intercalate sep xs = List.intercalate sep xs := rfl

/-- Infra `#string-length`: number of UTF-16 code units in a `JSString`. -/
def stringLength (s : JSString) : Nat :=
  s.length

/-- Infra `#string-code-point-length`: number of code points in any `StringLike` sequence. -/
@[simp] def stringCodePointLength {S C : Type} [Bikeshed2Lean.StringLike S C] (s : S) : Nat :=
  (Bikeshed2Lean.StringLike.toChars s).length

/-- Zero-based UTF-16 code unit lookup on `JSString` (returns `0` on out-of-bounds). -/
def stringCodeUnitAt (s : JSString) (i : Nat) : CodeUnit :=
  s[i]?.getD 0

/-- Zero-based code point lookup on any `StringLike` sequence. -/
def stringCodePointAt {S C : Type} [Bikeshed2Lean.StringLike S C] [Inhabited C] (s : S) (i : Nat) : C :=
  (Bikeshed2Lean.StringLike.toChars s)[i]?.getD default

/-- Infra `#string-is`: identical code unit sequence comparison. -/
def stringIs (a b : JSString) : Bool :=
  a == b

/-- Infra `#string-position-variable`: zero-based code point index into a string. -/
abbrev PositionVar := Nat

/-! ## Lists, Stacks, Queues, and Sets (`#lists`, `#stacks`, `#queues`, `#sets`) -/

/-- Infra `#list-append`. -/
def listAppend {α : Type} (xs : List α) (item : α) : List α :=
  xs ++ [item]

/-- Infra `#list-prepend`. -/
def listPrepend {α : Type} (xs : List α) (item : α) : List α :=
  item :: xs

/-- Infra `#list-replace`: replace all items matching `cond` with `replacement`. -/
def listReplace {α : Type} (xs : List α) (cond : α → Bool) (replacement : α) : List α :=
  xs.map (fun x => if cond x then replacement else x)

/-- Infra `#list-insert`: insert `item` before zero-based `idx`. -/
def listInsert {α : Type} (xs : List α) (idx : Nat) (item : α) : List α :=
  xs.take idx ++ [item] ++ xs.drop idx

/-- Primitive filter step for Infra `#list-remove`: remove all items matching `cond`. -/
def listRemoveWhere {α : Type} (xs : List α) (cond : α → Bool) : List α :=
  xs.filter (fun x => !cond x)

/-- Remove all items equal to `item` from a list. -/
def listRemoveItem {α : Type} [BEq α] (xs : List α) (item : α) : List α :=
  xs.filter (fun x => x != item)

/-- Infra `#list-empty`. -/
def listEmpty {α : Type} (_xs : List α) : List α :=
  []

/-- Infra `#list-contain`. -/
def listContains {α : Type} [BEq α] (xs : List α) (item : α) : Bool :=
  xs.contains item

/-- Infra `#list-size`. -/
def listSize {α : Type} (xs : List α) : Nat :=
  xs.length

/-- Infra `#list-is-empty`. -/
def listIsEmpty {α : Type} (xs : List α) : Bool :=
  xs.isEmpty

/-- Infra `#list-sort-in-ascending-order`: stable ascending sort given strict `<`. -/
def listSortAscending {α : Type} (xs : List α) (lessThan : α → α → Bool) : List α :=
  xs.mergeSort (fun a b => !(lessThan b a))

/-- Infra `#list-sort-in-descending-order`: stable descending sort given strict `<`. -/
def listSortDescending {α : Type} (xs : List α) (lessThan : α → α → Bool) : List α :=
  xs.mergeSort (fun a b => !(lessThan a b))

/-- Infra `#stack`. -/
abbrev Stack (α : Type) := List α

/-- Infra `#stack-pop`: remove and return the last item, or `none` if empty. -/
def stackPop {α : Type} (s : Stack α) : Option α × Stack α :=
  match s.reverse with
  | [] => (none, [])
  | last :: restRev => (some last, restRev.reverse)

/-- Infra `#stack-peek`: return the last item without modifying the stack. -/
def stackPeek {α : Type} (s : Stack α) : Option α :=
  s.getLast?

/-- Infra `#queue`. -/
abbrev Queue (α : Type) := List α

/-- Infra `#queue-dequeue`: remove and return the first item, or `none` if empty. -/
def queueDequeue {α : Type} (q : Queue α) : Option α × Queue α :=
  match q with
  | [] => (none, [])
  | first :: rest => (some first, rest)

/-- Infra `#ordered-set`. -/
abbrev OrderedSet (α : Type) := List α

/-- Infra `#the-range` (inclusive): `n` up to and including `m`. -/
def rangeInclusive (n m : Nat) : OrderedSet Nat :=
  if n ≤ m then List.range' n (m - n + 1) else []

/-- Infra `#the-exclusive-range`: `n` up to `m - 1`, or empty if `m ≤ n`. -/
def rangeExclusive (n m : Nat) : OrderedSet Nat :=
  if n < m then List.range' n (m - n) else []

/-! ## Ordered Maps (`#maps`) -/

/-- Infra `#ordered-map`: insertion-ordered list of unique-key entries. -/
abbrev OrderedMap (κ ν : Type) := List (κ × ν)

/-- Infra `#map-set`: update existing entry for `key` in place, or append `(key, val)`. -/
def mapSet {κ ν : Type} [BEq κ] (m : OrderedMap κ ν) (key : κ) (val : ν) : OrderedMap κ ν :=
  let rec go : List (κ × ν) → Bool × List (κ × ν)
    | [] => (false, [])
    | (k, v) :: rest =>
        if k == key then
          (true, (k, val) :: rest)
        else
          let (found, rest') := go rest
          (found, (k, v) :: rest')
  let (found, updated) := go m
  if found then updated else updated ++ [(key, val)]

/-- Infra `#map-remove`: remove all entries matching `cond`. -/
def mapRemoveWhere {κ ν : Type} (m : OrderedMap κ ν) (cond : κ → ν → Bool) : OrderedMap κ ν :=
  m.filter (fun (k, v) => !cond k v)

/-- Infra `#map-remove` by key: remove any entry whose key equals `key`. -/
def mapRemoveKey {κ ν : Type} [BEq κ] (m : OrderedMap κ ν) (key : κ) : OrderedMap κ ν :=
  m.filter (fun (k, _) => k != key)

/-- Infra `#map-clear`. -/
def mapClear {κ ν : Type} (_m : OrderedMap κ ν) : OrderedMap κ ν :=
  []

/-- Infra `#map-exists`: true iff an entry with key equal to `key` exists. -/
def mapExists {κ ν : Type} [BEq κ] (m : OrderedMap κ ν) (key : κ) : Bool :=
  m.any (fun (k, _) => k == key)

/-- Primitive entry value lookup returning `Option ν` (used by compiled `#map-get`). -/
def mapLookup? {κ ν : Type} [BEq κ] (m : OrderedMap κ ν) (key : κ) : Option ν :=
  (m.find? (fun (k, _) => k == key)).map Prod.snd

/-- Infra `#map-getting-the-keys`. -/
def mapKeys {κ ν : Type} (m : OrderedMap κ ν) : OrderedSet κ :=
  m.map Prod.fst

/-- Infra `#map-getting-the-values`. -/
def mapValues {κ ν : Type} (m : OrderedMap κ ν) : List ν :=
  m.map Prod.snd

/-- Infra `#map-sort-in-ascending-order`: stable ascending sort on entries. -/
def mapSortAscending {κ ν : Type} (m : OrderedMap κ ν)
    (lessThan : (κ × ν) → (κ × ν) → Bool) : OrderedMap κ ν :=
  listSortAscending m lessThan

/-- Infra `#map-sort-in-descending-order`: stable descending sort on entries. -/
def mapSortDescending {κ ν : Type} (m : OrderedMap κ ν)
    (lessThan : (κ × ν) → (κ × ν) → Bool) : OrderedMap κ ν :=
  listSortDescending m lessThan

end

end Infra
