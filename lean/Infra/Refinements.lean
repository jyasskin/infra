import Infra.Generated

/-!
# Post-Generated Refinement Ergonomics, Lossless `StringLike` Instances, and Bijection Proofs

Post-`Infra.Generated` companion module for the compiled proof-carrying refinement
types `Infra.ASCIIString` and `Infra.IsomorphicString` (ADR 0008).

Contains ONLY:
- `ASCIICodePoint` and `IsomorphicCodePoint` refined code-point types with `CharLike`
  instances, plus lossless `StringLike ASCIIString ASCIICodePoint` and
  `StringLike IsomorphicString IsomorphicCodePoint` instances (so polymorphic
  `Infra.Generated` string algorithms work directly on `ASCIIString` and
  `IsomorphicString` without manual wrappers);
- constructors (`empty`, `Inhabited`, `append`, `ofChar`, `push`, `ofList`, `replaceAt`,
  `intercalate`), coercions (`Coe ASCIIString IsomorphicString`), and checked runtime
  helpers (`asciiDecode?`);
- `@[simp]` `.val` / `.map .val` bridge theorems relating polymorphic `Infra.Generated`
  calls on `ASCIIString`/`IsomorphicString` to calls on `String`, plus compositional
  `isASCIIString` preservation lemmas; and
- formal codec bijection theorems for `isomorphicEncode`/`isomorphicDecode` and
  `asciiEncode`/`asciiDecode`.
-/

namespace Infra

open Bikeshed2Lean

/-! ## Empty, `Inhabited`, Subtype Coercion, and Concatenation -/

/-- The empty `ASCIIString` (`""`). -/
def ASCIIString.empty : ASCIIString :=
  ⟨"", by decide⟩

instance : Inhabited ASCIIString := ⟨ASCIIString.empty⟩

@[simp] theorem ASCIIString.empty_val : ASCIIString.empty.val = "" := rfl
@[simp] theorem ASCIIString.default_eq : (default : ASCIIString) = ASCIIString.empty := rfl
@[simp] theorem ASCIIString.toList_empty : ASCIIString.empty.toList = [] := rfl

/-- The empty `IsomorphicString` (`""`). -/
def IsomorphicString.empty : IsomorphicString :=
  ⟨"", by decide⟩

instance : Inhabited IsomorphicString := ⟨IsomorphicString.empty⟩

@[simp] theorem IsomorphicString.empty_val : IsomorphicString.empty.val = "" := rfl
@[simp] theorem IsomorphicString.default_eq : (default : IsomorphicString) = IsomorphicString.empty := rfl
@[simp] theorem IsomorphicString.toList_empty : IsomorphicString.empty.toList = [] := rfl

@[simp] theorem ASCIIString.val_eq_iff (a b : ASCIIString) : a.val = b.val ↔ a = b :=
  ⟨ASCIIString.ext, congrArg ASCIIString.val⟩

@[simp] theorem ASCIIString.beq_eq (a b : ASCIIString) : (a == b) = (a.val == b.val) := by
  by_cases h : a.val = b.val
  · have hab : a = b := ASCIIString.ext h
    simp [hab]
  · have hne : a ≠ b := fun heq => h (congrArg ASCIIString.val heq)
    simp [beq_eq_false_iff_ne.mpr hne, beq_eq_false_iff_ne.mpr h]

@[simp] theorem ASCIIString.bne_eq (a b : ASCIIString) : (a != b) = (a.val != b.val) := by
  simp [bne]

@[simp] theorem IsomorphicString.val_eq_iff (a b : IsomorphicString) : a.val = b.val ↔ a = b :=
  ⟨IsomorphicString.ext, congrArg IsomorphicString.val⟩

@[simp] theorem IsomorphicString.beq_eq (a b : IsomorphicString) : (a == b) = (a.val == b.val) := by
  by_cases h : a.val = b.val
  · have hab : a = b := IsomorphicString.ext h
    simp [hab]
  · have hne : a ≠ b := fun heq => h (congrArg IsomorphicString.val heq)
    simp [beq_eq_false_iff_ne.mpr hne, beq_eq_false_iff_ne.mpr h]

@[simp] theorem IsomorphicString.bne_eq (a b : IsomorphicString) : (a != b) = (a.val != b.val) := by
  simp [bne]

/-- Every `ASCIIString` (`0x00..0x7F`) is an `IsomorphicString` (`0x00..0xFF`). -/
def ASCIIString.toIsomorphic (s : ASCIIString) : IsomorphicString :=
  ⟨s.val, by
    have h := s.valid
    simp only [isASCIIString, isIsomorphicString, isASCIICodePoint,
      StringLike.toChars_string, CharLike.toNat_char,
      List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    intro c hc
    have := h c hc
    omega⟩

instance : Coe ASCIIString IsomorphicString := ⟨ASCIIString.toIsomorphic⟩

@[simp] theorem ASCIIString.toIsomorphic_val (s : ASCIIString) :
    s.toIsomorphic.val = s.val := rfl

/-- Concatenate two `ASCIIString`s, preserving the ASCII proof. -/
def ASCIIString.append (a b : ASCIIString) : ASCIIString :=
  ⟨a.val ++ b.val, by
    have ha := a.valid
    have hb := b.valid
    simp only [isASCIIString, StringLike.toChars_string, String.toList_append,
      List.all_eq_true, List.mem_append] at ha hb ⊢
    intro c hc
    cases hc with
    | inl h => exact ha c h
    | inr h => exact hb c h⟩

instance : Append ASCIIString := ⟨ASCIIString.append⟩

@[simp] theorem ASCIIString.append_val (a b : ASCIIString) :
    (a.append b).val = a.val ++ b.val := rfl

@[simp] theorem ASCIIString.happend_val (a b : ASCIIString) :
    (a ++ b).val = a.val ++ b.val := rfl

@[simp] theorem ASCIIString.toList_append (a b : ASCIIString) :
    (a.append b).toList = a.toList ++ b.toList := by
  simp [ASCIIString.toList, String.toList_append]

@[simp] theorem ASCIIString.toList_happend (a b : ASCIIString) :
    (a ++ b).toList = a.toList ++ b.toList :=
  ASCIIString.toList_append a b

/-- Concatenate two `IsomorphicString`s, preserving the isomorphic proof. -/
def IsomorphicString.append (a b : IsomorphicString) : IsomorphicString :=
  ⟨a.val ++ b.val, by
    have ha := a.valid
    have hb := b.valid
    simp only [isIsomorphicString, StringLike.toChars_string, String.toList_append,
      List.all_eq_true, List.mem_append] at ha hb ⊢
    intro c hc
    cases hc with
    | inl h => exact ha c h
    | inr h => exact hb c h⟩

instance : Append IsomorphicString := ⟨IsomorphicString.append⟩

@[simp] theorem IsomorphicString.append_val (a b : IsomorphicString) :
    (a.append b).val = a.val ++ b.val := rfl

@[simp] theorem IsomorphicString.happend_val (a b : IsomorphicString) :
    (a ++ b).val = a.val ++ b.val := rfl

@[simp] theorem IsomorphicString.toList_append (a b : IsomorphicString) :
    (a.append b).toList = a.toList ++ b.toList := by
  simp [IsomorphicString.toList, String.toList_append]

@[simp] theorem IsomorphicString.toList_happend (a b : IsomorphicString) :
    (a ++ b).toList = a.toList ++ b.toList :=
  IsomorphicString.toList_append a b

/-! ## Compositional `isASCIICodePoint` & `isASCIIString` Algebra Lemmas -/

/-- Every character in `s.val.toList` for `s : ASCIIString` is an ASCII code point. -/
theorem ASCIIString.mem_toList_isASCII (s : ASCIIString) {c : Char} (hc : c ∈ s.val.toList) :
    isASCIICodePoint c = true := by
  have hv := s.valid
  simp only [isASCIIString, StringLike.toChars_string, List.all_eq_true] at hv
  exact hv c hc

/-- Construct `isASCIIString s = true` from a per-character proof over `s.toList`. -/
theorem isASCIIString_of_forall (s : String)
    (h : ∀ c ∈ s.toList, isASCIICodePoint c = true) :
    isASCIIString s = true := by
  simp only [isASCIIString, StringLike.toChars_string, List.all_eq_true]
  exact h

@[simp] theorem isASCIIString_empty : isASCIIString "" = true := rfl

@[simp] theorem isASCIIString_append (a b : String) :
    isASCIIString (a ++ b) = (isASCIIString a && isASCIIString b) := by
  simp only [isASCIIString, StringLike.toChars_string, String.toList_append, List.all_append]

@[simp] theorem isASCIIString_push (s : String) (c : Char) :
    isASCIIString (s.push c) = (isASCIIString s && isASCIICodePoint c) := by
  simp only [isASCIIString, StringLike.toChars_string, String.toList_push,
    List.all_append, List.all_cons, List.all_nil, Bool.and_true]

@[simp] theorem isASCIIString_ofList (cs : List Char) :
    isASCIIString (String.ofList cs) = cs.all isASCIICodePoint := by
  simp only [isASCIIString, StringLike.toChars_string, String.toList_ofList]

theorem isASCIIString_replaceAt (s : String) (idx : Nat) (c : Char)
    (hs : isASCIIString s = true) (hc : isASCIICodePoint c = true) :
    isASCIIString (String.ofList (Bikeshed2Lean.replaceAt s.toList idx c)) = true := by
  simp only [isASCIIString, StringLike.toChars_string, String.toList_ofList,
    List.all_eq_true] at hs ⊢
  intro ch hch
  cases Bikeshed2Lean.mem_replaceAt s.toList idx c hch with
  | inl hm => exact hs ch hm
  | inr heq => exact heq ▸ hc

theorem isASCIICodePoint_of_isASCIIDigit (c : Char) (h : isASCIIDigit c = true) :
    isASCIICodePoint c = true := by
  simp only [isASCIIDigit, isASCIICodePoint, CharLike.toNat_char,
    Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  omega

theorem isASCIICodePoint_of_isASCIIAlpha (c : Char) (h : isASCIIAlpha c = true) :
    isASCIICodePoint c = true := by
  simp only [isASCIIAlpha, isASCIIUpperAlpha, isASCIILowerAlpha, isASCIICodePoint,
    CharLike.toNat_char, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  omega

theorem isASCIICodePoint_of_isASCIIAlphanumeric (c : Char) (h : isASCIIAlphanumeric c = true) :
    isASCIICodePoint c = true := by
  simp only [isASCIIAlphanumeric, Bool.or_eq_true] at h
  cases h with
  | inl hd => exact isASCIICodePoint_of_isASCIIDigit c hd
  | inr ha => exact isASCIICodePoint_of_isASCIIAlpha c ha

theorem isASCIICodePoint_asciiLowerChar (c : Char) (h : isASCIICodePoint c = true) :
    isASCIICodePoint (asciiLowerChar c) = true := by
  simp only [asciiLowerChar, isASCIIUpperAlpha, isASCIICodePoint, CharLike.toNat_char,
    CharLike.ofNat_char, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  split
  · rename_i hup
    have hvalid : (c.toNat + 32).isValidChar := Or.inl (by omega)
    have hto : (Char.ofNat (c.toNat + 32)).toNat = c.toNat + 32 := by
      rw [Char.ofNat, dite_eq_left_of_eq_true (eq_true hvalid)]; rfl
    omega
  · exact h

theorem isASCIICodePoint_asciiUpperChar (c : Char) (h : isASCIICodePoint c = true) :
    isASCIICodePoint (asciiUpperChar c) = true := by
  simp only [asciiUpperChar, isASCIILowerAlpha, isASCIICodePoint, CharLike.toNat_char,
    CharLike.ofNat_char, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  split
  · rename_i hlo
    have hvalid : (c.toNat - 32).isValidChar := Or.inl (by omega)
    have hto : (Char.ofNat (c.toNat - 32)).toNat = c.toNat - 32 := by
      rw [Char.ofNat, dite_eq_left_of_eq_true (eq_true hvalid)]; rfl
    omega
  · exact h

/-! ## Additional `ASCIIString` Operations -/

/-- True iff the underlying `String` is empty. -/
def ASCIIString.isEmpty (s : ASCIIString) : Bool :=
  s.val.isEmpty

@[simp] theorem ASCIIString.isEmpty_eq (s : ASCIIString) :
    s.isEmpty = s.val.isEmpty := rfl

theorem ASCIIString.isEmpty_eq_false_iff (s : ASCIIString) :
    s.isEmpty = false ↔ s.val ≠ "" := by
  simp [ASCIIString.isEmpty]

/-- Construct a single-character `ASCIIString` from an ASCII `Char`. -/
def ASCIIString.ofChar (c : Char) (h : isASCIICodePoint c = true := by decide) : ASCIIString :=
  ⟨String.singleton c, by
    simp only [isASCIIString, StringLike.toChars_string, String.toList_singleton,
      List.all_cons, List.all_nil, Bool.and_true]
    exact h⟩

@[simp] theorem ASCIIString.ofChar_val (c : Char) (h : isASCIICodePoint c = true) :
    (ASCIIString.ofChar c h).val = String.singleton c := rfl

@[simp] theorem ASCIIString.toList_ofChar (c : Char) (h : isASCIICodePoint c = true) :
    (ASCIIString.ofChar c h).toList = [c] := by
  simp [ASCIIString.toList, ASCIIString.ofChar]

/-- Append a single ASCII `Char` to an `ASCIIString`. -/
def ASCIIString.push (s : ASCIIString) (c : Char)
    (h : isASCIICodePoint c = true := by decide) : ASCIIString :=
  ⟨s.val.push c, by simp [isASCIIString_push, s.valid, h]⟩

@[simp] theorem ASCIIString.push_val (s : ASCIIString) (c : Char)
    (h : isASCIICodePoint c = true) :
    (s.push c h).val = s.val.push c := rfl

@[simp] theorem ASCIIString.toList_push (s : ASCIIString) (c : Char)
    (h : isASCIICodePoint c = true) :
    (s.push c h).toList = s.toList ++ [c] := by
  simp [ASCIIString.toList, ASCIIString.push, String.toList_push]

/-- Construct an `ASCIIString` from a list of verified ASCII `Char`s. -/
def ASCIIString.ofList (cs : List Char) (h : cs.all isASCIICodePoint = true) : ASCIIString :=
  ⟨String.ofList cs, by simp [isASCIIString_ofList, h]⟩

@[simp] theorem ASCIIString.ofList_val (cs : List Char) (h : cs.all isASCIICodePoint = true) :
    (ASCIIString.ofList cs h).val = String.ofList cs := rfl

@[simp] theorem ASCIIString.toList_ofList (cs : List Char) (h : cs.all isASCIICodePoint = true) :
    (ASCIIString.ofList cs h).toList = cs := by
  simp [ASCIIString.toList, ASCIIString.ofList]

/-- Replace the code point at 0-based `idx` in an `ASCIIString` with an ASCII `Char`. -/
def ASCIIString.replaceAt (s : ASCIIString) (idx : Nat) (c : Char)
    (h : isASCIICodePoint c = true := by decide) : ASCIIString :=
  ⟨String.ofList (Bikeshed2Lean.replaceAt s.val.toList idx c),
    isASCIIString_replaceAt s.val idx c s.valid h⟩

@[simp] theorem ASCIIString.replaceAt_val (s : ASCIIString) (idx : Nat) (c : Char)
    (h : isASCIICodePoint c = true) :
    (s.replaceAt idx c h).val = String.ofList (Bikeshed2Lean.replaceAt s.val.toList idx c) := rfl

@[simp] theorem ASCIIString.toList_replaceAt (s : ASCIIString) (idx : Nat) (c : Char)
    (h : isASCIICodePoint c = true) :
    (s.replaceAt idx c h).toList = Bikeshed2Lean.replaceAt s.toList idx c := by
  simp [ASCIIString.toList, ASCIIString.replaceAt]

/-- Join a list of `ASCIIString`s with an `ASCIIString` separator. -/
def ASCIIString.intercalate (sep : ASCIIString) : List ASCIIString → ASCIIString
  | [] => ASCIIString.empty
  | [x] => x
  | x :: xs => x ++ sep ++ ASCIIString.intercalate sep xs

@[simp] theorem ASCIIString.intercalate_nil (sep : ASCIIString) :
    ASCIIString.intercalate sep [] = ASCIIString.empty := rfl

@[simp] theorem ASCIIString.intercalate_singleton (sep x : ASCIIString) :
    ASCIIString.intercalate sep [x] = x := rfl

@[simp] theorem ASCIIString.intercalate_cons_cons (sep x y : ASCIIString) (rest : List ASCIIString) :
    ASCIIString.intercalate sep (x :: y :: rest) = x ++ sep ++ ASCIIString.intercalate sep (y :: rest) := rfl

@[simp] theorem ASCIIString.toList_intercalate (sep : ASCIIString) :
    ∀ xs : List ASCIIString,
      (ASCIIString.intercalate sep xs).toList = List.intercalate sep.toList (xs.map ASCIIString.toList)
  | [] => rfl
  | [x] => by simp [List.intercalate]
  | x :: y :: rest => by
      have ih := ASCIIString.toList_intercalate sep (y :: rest)
      simp only [ASCIIString.intercalate_cons_cons, ASCIIString.toList_happend, List.map_cons,
        List.intercalate, List.intersperse, List.flatten_cons, List.append_assoc] at ih ⊢
      rw [ih]

/-- Join a list of `IsomorphicString`s with an `IsomorphicString` separator. -/
def IsomorphicString.intercalate (sep : IsomorphicString) : List IsomorphicString → IsomorphicString
  | [] => IsomorphicString.empty
  | [x] => x
  | x :: xs => x ++ sep ++ IsomorphicString.intercalate sep xs

@[simp] theorem IsomorphicString.intercalate_nil (sep : IsomorphicString) :
    IsomorphicString.intercalate sep [] = IsomorphicString.empty := rfl

@[simp] theorem IsomorphicString.intercalate_singleton (sep x : IsomorphicString) :
    IsomorphicString.intercalate sep [x] = x := rfl

@[simp] theorem IsomorphicString.intercalate_cons_cons (sep x y : IsomorphicString)
    (rest : List IsomorphicString) :
    IsomorphicString.intercalate sep (x :: y :: rest) =
      x ++ sep ++ IsomorphicString.intercalate sep (y :: rest) := rfl

@[simp] theorem IsomorphicString.toList_intercalate (sep : IsomorphicString) :
    ∀ xs : List IsomorphicString,
      (IsomorphicString.intercalate sep xs).toList =
        List.intercalate sep.toList (xs.map IsomorphicString.toList)
  | [] => rfl
  | [x] => by simp [List.intercalate]
  | x :: y :: rest => by
      have ih := IsomorphicString.toList_intercalate sep (y :: rest)
      simp only [IsomorphicString.intercalate_cons_cons, IsomorphicString.toList_happend,
        List.map_cons, List.intercalate, List.intersperse, List.flatten_cons,
        List.append_assoc] at ih ⊢
      rw [ih]

/-- Every character in `s.val.toList` for `s : IsomorphicString` has code point `≤ 0xFF`. -/
theorem IsomorphicString.mem_toList_le (s : IsomorphicString) {c : Char}
    (hc : c ∈ s.val.toList) : c.toNat ≤ 0xFF := by
  have hv := s.valid
  simp only [isIsomorphicString, StringLike.toChars_string, CharLike.toNat_char,
    List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hv
  exact (hv c hc).2

/-! ## Refined Code-Point Types & Lossless `CharLike` / `StringLike` Instances -/

/-- Proof-carrying ASCII code point (`U+0000..U+007F`). -/
structure ASCIICodePoint where
  val : Char
  valid : isASCIICodePoint val = true := by decide

@[ext] theorem ASCIICodePoint.ext {a b : ASCIICodePoint} (h : a.val = b.val) : a = b := by
  cases a; cases b; cases h; rfl

instance : DecidableEq ASCIICodePoint := fun a b =>
  match decEq a.val b.val with
  | isTrue h => isTrue (by cases a; cases b; cases h; rfl)
  | isFalse h => isFalse (fun heq => h (congrArg ASCIICodePoint.val heq))

instance : Repr ASCIICodePoint where
  reprPrec c prec := reprPrec c.val prec

instance : Inhabited ASCIICodePoint := ⟨⟨'\x00', by decide⟩⟩

instance : Coe ASCIICodePoint Char := ⟨ASCIICodePoint.val⟩

@[simp] theorem ASCIICodePoint.val_eq_iff (a b : ASCIICodePoint) : a.val = b.val ↔ a = b :=
  ⟨ASCIICodePoint.ext, congrArg ASCIICodePoint.val⟩

@[simp] theorem ASCIICodePoint.beq_eq (a b : ASCIICodePoint) : (a == b) = (a.val == b.val) := by
  by_cases h : a.val = b.val
  · have hab : a = b := ASCIICodePoint.ext h
    simp [hab]
  · have hne : a ≠ b := fun heq => h (congrArg ASCIICodePoint.val heq)
    simp [beq_eq_false_iff_ne.mpr hne, beq_eq_false_iff_ne.mpr h]

@[simp] theorem ASCIICodePoint.bne_eq (a b : ASCIICodePoint) : (a != b) = (a.val != b.val) := by
  simp [bne]

/-- Checked constructor from `Char` to `ASCIICodePoint`. -/
def ASCIICodePoint.of? (c : Char) : Option ASCIICodePoint :=
  if h : isASCIICodePoint c = true then some ⟨c, h⟩ else none

/-- Total constructor from `Nat` to `ASCIICodePoint` (out-of-range maps to `default`). -/
def ASCIICodePoint.ofNat (n : Nat) : ASCIICodePoint :=
  if h : n ≤ 0x7F then
    ⟨Char.ofNat n, by
      have hvalid : n.isValidChar := Or.inl (by omega)
      have hto : (Char.ofNat n).toNat = n := by
        rw [Char.ofNat, dite_eq_left_of_eq_true (eq_true hvalid)]; rfl
      simp only [isASCIICodePoint, CharLike.toNat_char, hto, Bool.and_eq_true, decide_eq_true_eq]
      omega⟩
  else
    default

/-- Total constructor from `Char` to `ASCIICodePoint` (non-ASCII maps to `default`). -/
def ASCIICodePoint.ofChar (c : Char) : ASCIICodePoint :=
  if h : isASCIICodePoint c = true then ⟨c, h⟩ else default

instance : CharLike ASCIICodePoint where
  toNat c := c.val.toNat
  ofNat := ASCIICodePoint.ofNat
  ofChar := ASCIICodePoint.ofChar

@[simp] theorem CharLike.toNat_asciiCodePoint (c : ASCIICodePoint) :
    CharLike.toNat c = c.val.toNat := rfl

@[simp] theorem CharLike.ofNat_asciiCodePoint (n : Nat) :
    (CharLike.ofNat n : ASCIICodePoint) = ASCIICodePoint.ofNat n := rfl

@[simp] theorem CharLike.ofChar_asciiCodePoint (c : Char) :
    (CharLike.ofChar c : ASCIICodePoint) = ASCIICodePoint.ofChar c := rfl

@[simp] theorem ASCIICodePoint.ofNat_val_of_le (n : Nat) (h : n ≤ 0x7F) :
    (ASCIICodePoint.ofNat n).val = Char.ofNat n := by
  simp [ASCIICodePoint.ofNat, h]

@[simp] theorem ASCIICodePoint.ofChar_val_of_valid (c : Char) (h : isASCIICodePoint c = true) :
    (ASCIICodePoint.ofChar c).val = c := by
  simp [ASCIICodePoint.ofChar, h]

/-- Convert an `ASCIIString` losslessly to its list of `ASCIICodePoint`s. -/
def ASCIIString.toCodePoints (s : ASCIIString) : List ASCIICodePoint :=
  s.val.toList.attach.map fun ⟨c, hc⟩ => ⟨c, s.mem_toList_isASCII hc⟩

/-- Build an `ASCIIString` losslessly from a list of `ASCIICodePoint`s. -/
def ASCIIString.ofCodePoints (cs : List ASCIICodePoint) : ASCIIString :=
  ⟨String.ofList (cs.map ASCIICodePoint.val), by
    simp only [isASCIIString, StringLike.toChars_string, String.toList_ofList,
      List.all_eq_true, List.mem_map]
    rintro _ ⟨c, _, rfl⟩
    exact c.valid⟩

instance : StringLike ASCIIString ASCIICodePoint where
  toChars := ASCIIString.toCodePoints
  ofChars := ASCIIString.ofCodePoints
  empty := ASCIIString.empty
  push s c := s.push c.val c.valid
  prepend c s := ASCIIString.ofChar c.val c.valid ++ s
  intercalate := ASCIIString.intercalate

@[simp] theorem StringLike.empty_asciiString :
    (StringLike.empty : ASCIIString) = ASCIIString.empty := rfl

@[simp] theorem StringLike.toChars_asciiString_map_val (s : ASCIIString) :
    (StringLike.toChars s : List ASCIICodePoint).map ASCIICodePoint.val = s.val.toList := by
  simp [StringLike.toChars, ASCIIString.toCodePoints, List.map_map, Function.comp_def]

@[simp] theorem StringLike.toChars_asciiString_length (s : ASCIIString) :
    (StringLike.toChars s : List ASCIICodePoint).length = s.val.toList.length := by
  simp [StringLike.toChars, ASCIIString.toCodePoints]

@[simp] theorem StringLike.ofChars_asciiString_val (cs : List ASCIICodePoint) :
    (StringLike.ofChars cs : ASCIIString).val = String.ofList (cs.map ASCIICodePoint.val) := rfl

@[simp] theorem StringLike.ofChars_asciiString_toList (cs : List ASCIICodePoint) :
    (StringLike.ofChars cs : ASCIIString).toList = cs.map ASCIICodePoint.val := by
  simp [ASCIIString.toList]

@[simp] theorem StringLike.ofChars_toChars_asciiString (s : ASCIIString) :
    (StringLike.ofChars (StringLike.toChars s : List ASCIICodePoint) : ASCIIString) = s := by
  apply ASCIIString.ext
  simp [String.ofList_toList]

@[simp] theorem StringLike.toChars_ofChars_asciiString (cs : List ASCIICodePoint) :
    (StringLike.toChars (StringLike.ofChars cs : ASCIIString) : List ASCIICodePoint) = cs := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    apply ASCIICodePoint.ext
    have hmap := congrArg (fun l => l[i]?) (StringLike.toChars_asciiString_map_val (StringLike.ofChars cs))
    simp only [List.getElem?_map, List.getElem?_eq_getElem h1, Option.map_some,
      StringLike.ofChars_asciiString_val, String.toList_ofList,
      List.getElem?_eq_getElem h2] at hmap
    exact Option.some.inj hmap

@[simp] theorem StringLike.push_asciiString_val (s : ASCIIString) (c : ASCIICodePoint) :
    (StringLike.push s c).val = s.val.push c.val := rfl

@[simp] theorem StringLike.prepend_asciiString_val (c : ASCIICodePoint) (s : ASCIIString) :
    (StringLike.prepend c s).val = String.singleton c.val ++ s.val := rfl

@[simp] theorem StringLike.intercalate_asciiString (sep : ASCIIString) (xs : List ASCIIString) :
    StringLike.intercalate sep xs = ASCIIString.intercalate sep xs := rfl

/-- Proof-carrying isomorphic code point (`U+0000..U+00FF`). -/
structure IsomorphicCodePoint where
  val : Char
  valid : val.toNat ≤ 0xFF := by decide

@[ext] theorem IsomorphicCodePoint.ext {a b : IsomorphicCodePoint} (h : a.val = b.val) : a = b := by
  cases a; cases b; cases h; rfl

instance : DecidableEq IsomorphicCodePoint := fun a b =>
  match decEq a.val b.val with
  | isTrue h => isTrue (by cases a; cases b; cases h; rfl)
  | isFalse h => isFalse (fun heq => h (congrArg IsomorphicCodePoint.val heq))

instance : Repr IsomorphicCodePoint where
  reprPrec c prec := reprPrec c.val prec

instance : Inhabited IsomorphicCodePoint := ⟨⟨'\x00', by decide⟩⟩

instance : Coe IsomorphicCodePoint Char := ⟨IsomorphicCodePoint.val⟩

@[simp] theorem IsomorphicCodePoint.val_eq_iff (a b : IsomorphicCodePoint) :
    a.val = b.val ↔ a = b :=
  ⟨IsomorphicCodePoint.ext, congrArg IsomorphicCodePoint.val⟩

@[simp] theorem IsomorphicCodePoint.beq_eq (a b : IsomorphicCodePoint) :
    (a == b) = (a.val == b.val) := by
  by_cases h : a.val = b.val
  · have hab : a = b := IsomorphicCodePoint.ext h
    simp [hab]
  · have hne : a ≠ b := fun heq => h (congrArg IsomorphicCodePoint.val heq)
    simp [beq_eq_false_iff_ne.mpr hne, beq_eq_false_iff_ne.mpr h]

@[simp] theorem IsomorphicCodePoint.bne_eq (a b : IsomorphicCodePoint) :
    (a != b) = (a.val != b.val) := by
  simp [bne]

/-- Checked constructor from `Char` to `IsomorphicCodePoint`. -/
def IsomorphicCodePoint.of? (c : Char) : Option IsomorphicCodePoint :=
  if h : c.toNat ≤ 0xFF then some ⟨c, h⟩ else none

/-- Total constructor from `Nat` to `IsomorphicCodePoint` (out-of-range maps to `default`). -/
def IsomorphicCodePoint.ofNat (n : Nat) : IsomorphicCodePoint :=
  if h : n ≤ 0xFF then
    ⟨Char.ofNat n, by
      have hvalid : n.isValidChar := Or.inl (by omega)
      have hto : (Char.ofNat n).toNat = n := by
        rw [Char.ofNat, dite_eq_left_of_eq_true (eq_true hvalid)]; rfl
      omega⟩
  else
    default

/-- Total constructor from `Char` to `IsomorphicCodePoint` (code point `> 0xFF` maps to `default`). -/
def IsomorphicCodePoint.ofChar (c : Char) : IsomorphicCodePoint :=
  if h : c.toNat ≤ 0xFF then ⟨c, h⟩ else default

instance : CharLike IsomorphicCodePoint where
  toNat c := c.val.toNat
  ofNat := IsomorphicCodePoint.ofNat
  ofChar := IsomorphicCodePoint.ofChar

@[simp] theorem CharLike.toNat_isomorphicCodePoint (c : IsomorphicCodePoint) :
    CharLike.toNat c = c.val.toNat := rfl

@[simp] theorem CharLike.ofNat_isomorphicCodePoint (n : Nat) :
    (CharLike.ofNat n : IsomorphicCodePoint) = IsomorphicCodePoint.ofNat n := rfl

@[simp] theorem CharLike.ofChar_isomorphicCodePoint (c : Char) :
    (CharLike.ofChar c : IsomorphicCodePoint) = IsomorphicCodePoint.ofChar c := rfl

@[simp] theorem IsomorphicCodePoint.ofNat_val_of_le (n : Nat) (h : n ≤ 0xFF) :
    (IsomorphicCodePoint.ofNat n).val = Char.ofNat n := by
  simp [IsomorphicCodePoint.ofNat, h]

@[simp] theorem IsomorphicCodePoint.ofChar_val_of_valid (c : Char) (h : c.toNat ≤ 0xFF) :
    (IsomorphicCodePoint.ofChar c).val = c := by
  simp [IsomorphicCodePoint.ofChar, h]

/-- Convert an `IsomorphicString` losslessly to its list of `IsomorphicCodePoint`s. -/
def IsomorphicString.toCodePoints (s : IsomorphicString) : List IsomorphicCodePoint :=
  s.val.toList.attach.map fun ⟨c, hc⟩ => ⟨c, s.mem_toList_le hc⟩

/-- Build an `IsomorphicString` losslessly from a list of `IsomorphicCodePoint`s. -/
def IsomorphicString.ofCodePoints (cs : List IsomorphicCodePoint) : IsomorphicString :=
  ⟨String.ofList (cs.map IsomorphicCodePoint.val), by
    simp only [isIsomorphicString, StringLike.toChars_string, String.toList_ofList,
      CharLike.toNat_char, List.all_eq_true, List.mem_map, Bool.and_eq_true, decide_eq_true_eq]
    rintro _ ⟨c, _, rfl⟩
    exact ⟨Nat.zero_le _, c.valid⟩⟩

instance : StringLike IsomorphicString IsomorphicCodePoint where
  toChars := IsomorphicString.toCodePoints
  ofChars := IsomorphicString.ofCodePoints
  empty := IsomorphicString.empty
  push s c := ⟨s.val.push c.val, by
    have hv := s.valid
    simp only [isIsomorphicString, StringLike.toChars_string, String.toList_push,
      CharLike.toNat_char, List.all_append, List.all_cons, List.all_nil,
      Bool.and_eq_true, decide_eq_true_eq] at hv ⊢
    exact ⟨hv, ⟨⟨Nat.zero_le _, c.valid⟩, trivial⟩⟩⟩
  prepend c s := ⟨String.singleton c.val ++ s.val, by
    have hv := s.valid
    simp only [isIsomorphicString, StringLike.toChars_string, String.toList_append,
      String.toList_singleton, CharLike.toNat_char, List.all_append, List.all_cons, List.all_nil,
      Bool.and_eq_true, decide_eq_true_eq] at hv ⊢
    exact ⟨⟨⟨Nat.zero_le _, c.valid⟩, trivial⟩, hv⟩⟩
  intercalate := IsomorphicString.intercalate

@[simp] theorem StringLike.empty_isomorphicString :
    (StringLike.empty : IsomorphicString) = IsomorphicString.empty := rfl

@[simp] theorem StringLike.toChars_isomorphicString_map_val (s : IsomorphicString) :
    (StringLike.toChars s : List IsomorphicCodePoint).map IsomorphicCodePoint.val = s.val.toList := by
  simp [StringLike.toChars, IsomorphicString.toCodePoints, List.map_map, Function.comp_def]

@[simp] theorem StringLike.toChars_isomorphicString_length (s : IsomorphicString) :
    (StringLike.toChars s : List IsomorphicCodePoint).length = s.val.toList.length := by
  simp [StringLike.toChars, IsomorphicString.toCodePoints]

@[simp] theorem StringLike.ofChars_isomorphicString_val (cs : List IsomorphicCodePoint) :
    (StringLike.ofChars cs : IsomorphicString).val = String.ofList (cs.map IsomorphicCodePoint.val) := rfl

@[simp] theorem StringLike.ofChars_isomorphicString_toList (cs : List IsomorphicCodePoint) :
    (StringLike.ofChars cs : IsomorphicString).toList = cs.map IsomorphicCodePoint.val := by
  simp [IsomorphicString.toList]

@[simp] theorem StringLike.ofChars_toChars_isomorphicString (s : IsomorphicString) :
    (StringLike.ofChars (StringLike.toChars s : List IsomorphicCodePoint) : IsomorphicString) = s := by
  apply IsomorphicString.ext
  simp [String.ofList_toList]

@[simp] theorem StringLike.toChars_ofChars_isomorphicString (cs : List IsomorphicCodePoint) :
    (StringLike.toChars (StringLike.ofChars cs : IsomorphicString) : List IsomorphicCodePoint) = cs := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    apply IsomorphicCodePoint.ext
    have hmap := congrArg (fun l => l[i]?)
      (StringLike.toChars_isomorphicString_map_val (StringLike.ofChars cs))
    simp only [List.getElem?_map, List.getElem?_eq_getElem h1, Option.map_some,
      StringLike.ofChars_isomorphicString_val, String.toList_ofList,
      List.getElem?_eq_getElem h2] at hmap
    exact Option.some.inj hmap

@[simp] theorem StringLike.push_isomorphicString_val (s : IsomorphicString)
    (c : IsomorphicCodePoint) :
    (StringLike.push s c).val = s.val.push c.val := rfl

@[simp] theorem StringLike.prepend_isomorphicString_val (c : IsomorphicCodePoint)
    (s : IsomorphicString) :
    (StringLike.prepend c s).val = String.singleton c.val ++ s.val := rfl

@[simp] theorem StringLike.intercalate_isomorphicString (sep : IsomorphicString)
    (xs : List IsomorphicString) :
    StringLike.intercalate sep xs = IsomorphicString.intercalate sep xs := rfl

/-- Checked runtime wrapper around compiled `Infra.asciiDecode` for untrusted byte sequences. -/
def asciiDecode? (input : ByteSequence) : Option ASCIIString :=
  if h : input.all isASCIIByte = true then some (asciiDecode input h) else none

/-! ## Private Sequence-Membership Helper Lemmas -/

private theorem mem_dropWhile {α : Type} (p : α → Bool) :
    ∀ (xs : List α) {x : α}, x ∈ Bikeshed2Lean.dropWhile p xs → x ∈ xs
  | [], _, hx => hx
  | y :: ys, x, hx => by
      simp only [Bikeshed2Lean.dropWhile] at hx
      split at hx
      · exact List.mem_cons_of_mem y (mem_dropWhile p ys hx)
      · exact hx

private theorem mem_trimList {α : Type} (p : α → Bool) (xs : List α) {x : α}
    (hx : x ∈ Bikeshed2Lean.trimList p xs) : x ∈ xs := by
  simp only [Bikeshed2Lean.trimList, Bikeshed2Lean.dropWhileEnd, List.mem_reverse] at hx
  exact mem_dropWhile p xs (List.mem_reverse.mp (mem_dropWhile p (Bikeshed2Lean.dropWhile p xs).reverse hx))

private theorem mem_collapseRunsAux {α : Type} (p : α → Bool) (rep : α) :
    ∀ (inRun : Bool) (xs : List α) {x : α},
      x ∈ Bikeshed2Lean.collapseRunsAux p rep inRun xs → x = rep ∨ x ∈ xs
  | _, [], _, hx => by simp [Bikeshed2Lean.collapseRunsAux] at hx
  | inRun, y :: ys, x, hx => by
      simp only [Bikeshed2Lean.collapseRunsAux] at hx
      split at hx
      · split at hx
        · cases mem_collapseRunsAux p rep true ys hx with
          | inl h => exact Or.inl h
          | inr h => exact Or.inr (List.mem_cons_of_mem y h)
        · simp only [List.mem_cons] at hx
          cases hx with
          | inl h => exact Or.inl h
          | inr h =>
              cases mem_collapseRunsAux p rep true ys h with
              | inl h1 => exact Or.inl h1
              | inr h2 => exact Or.inr (List.mem_cons_of_mem y h2)
      · simp only [List.mem_cons] at hx
        cases hx with
        | inl h => exact Or.inr (by simp [h])
        | inr h =>
            cases mem_collapseRunsAux p rep false ys h with
            | inl h1 => exact Or.inl h1
            | inr h2 => exact Or.inr (List.mem_cons_of_mem y h2)

private theorem mem_replacePair {α : Type} [BEq α] (a b rep : α) :
    ∀ (xs : List α) {x : α}, x ∈ Bikeshed2Lean.replacePair a b rep xs → x = rep ∨ x ∈ xs
  | [], _, hx => by simp [Bikeshed2Lean.replacePair] at hx
  | [y], _, hx => Or.inr hx
  | y :: z :: rest, x, hx => by
      simp only [Bikeshed2Lean.replacePair] at hx
      split at hx
      · simp only [List.mem_cons] at hx
        cases hx with
        | inl h => exact Or.inl h
        | inr h =>
            cases mem_replacePair a b rep rest h with
            | inl h1 => exact Or.inl h1
            | inr h2 => exact Or.inr (List.mem_cons_of_mem y (List.mem_cons_of_mem z h2))
      · simp only [List.mem_cons] at hx
        cases hx with
        | inl h => exact Or.inr (by simp [h])
        | inr h =>
            cases mem_replacePair a b rep (z :: rest) h with
            | inl h1 => exact Or.inl h1
            | inr h2 => exact Or.inr (List.mem_cons_of_mem y h2)

private theorem mem_collectWhileAux {α : Type} (p : α → Bool) (xs : List α) (pos : Nat)
    (acc : List α) {x : α} (hx : x ∈ (Bikeshed2Lean.collectWhileAux p xs pos acc).1) :
    x ∈ acc ∨ x ∈ xs := by
  unfold Bikeshed2Lean.collectWhileAux at hx
  split at hx
  · rename_i hlt
    split at hx
    · have ih := mem_collectWhileAux p xs (pos + 1) (acc ++ [xs[pos]]) hx
      cases ih with
      | inl hmem =>
          simp only [List.mem_append, List.mem_singleton] at hmem
          cases hmem with
          | inl ha => exact Or.inl ha
          | inr heq => exact Or.inr (heq ▸ List.getElem_mem hlt)
      | inr hxs => exact Or.inr hxs
    · exact Or.inl hx
  · exact Or.inl hx
termination_by xs.length - pos
decreasing_by omega

private theorem mem_collectWhile {α : Type} (p : α → Bool) (xs : List α) (pos : Nat)
    {x : α} (hx : x ∈ (Bikeshed2Lean.collectWhile p xs pos).1) : x ∈ xs := by
  have h := mem_collectWhileAux p xs pos [] hx
  simpa using h

/-! ## `ASCIIString` Preservation Lemmas (on `String`) -/

@[simp] theorem isASCIIString_asciiLowercase (s : String) (h : isASCIIString s = true) :
    isASCIIString (asciiLowercase s) = true := by
  simp only [isASCIIString, asciiLowercase, StringLike.toChars_string, StringLike.ofChars_string,
    String.toList_ofList, List.all_eq_true, List.mem_map] at h ⊢
  rintro _ ⟨c, hc, rfl⟩
  exact isASCIICodePoint_asciiLowerChar c (h c hc)

@[simp] theorem isASCIIString_asciiUppercase (s : String) (h : isASCIIString s = true) :
    isASCIIString (asciiUppercase s) = true := by
  simp only [isASCIIString, asciiUppercase, StringLike.toChars_string, StringLike.ofChars_string,
    String.toList_ofList, List.all_eq_true, List.mem_map] at h ⊢
  rintro _ ⟨c, hc, rfl⟩
  exact isASCIICodePoint_asciiUpperChar c (h c hc)

theorem isASCIIString_stripNewlines (s : String) (h : isASCIIString s = true) :
    isASCIIString (stripNewlines s) = true := by
  simp only [isASCIIString, stripNewlines, StringLike.toChars_string, StringLike.ofChars_string,
    String.toList_ofList, List.all_eq_true, List.mem_filter] at h ⊢
  intro c hc
  exact h c hc.1

theorem isASCIIString_normalizeNewlines (s : String) (h : isASCIIString s = true) :
    isASCIIString (normalizeNewlines s) = true := by
  simp only [isASCIIString, normalizeNewlines, StringLike.toChars_string, StringLike.ofChars_string,
    String.toList_ofList, CharLike.ofChar_char, List.all_eq_true, List.mem_map] at h ⊢
  rintro _ ⟨c, hc, rfl⟩
  split
  · decide
  · cases mem_replacePair '\r' '\n' '\n' s.toList hc with
    | inl heq => subst heq; decide
    | inr hmem => exact h c hmem

theorem isASCIIString_stripLeadingAndTrailingASCIIWhitespace (s : String)
    (h : isASCIIString s = true) :
    isASCIIString (stripLeadingAndTrailingASCIIWhitespace s) = true := by
  simp only [isASCIIString, stripLeadingAndTrailingASCIIWhitespace, StringLike.toChars_string,
    StringLike.ofChars_string, String.toList_ofList, List.all_eq_true] at h ⊢
  intro c hc
  exact h c (mem_trimList isASCIIWhitespace s.toList hc)

theorem isASCIIString_stripAndCollapseASCIIWhitespace (s : String)
    (h : isASCIIString s = true) :
    isASCIIString (stripAndCollapseASCIIWhitespace s) = true := by
  simp only [isASCIIString, stripAndCollapseASCIIWhitespace, StringLike.toChars_string,
    StringLike.ofChars_string, String.toList_ofList, CharLike.ofChar_char,
    List.all_eq_true] at h ⊢
  intro c hc
  have h1 := mem_trimList isASCIIWhitespace _ hc
  cases mem_collapseRunsAux isASCIIWhitespace ' ' false s.toList h1 with
  | inl heq => subst heq; decide
  | inr hmem => exact h c hmem

private theorem isASCIIString_collectCodePoints_fst (cond : Char → Bool) (s : String) (pos : Nat)
    (h : isASCIIString s = true) :
    isASCIIString (collectCodePoints cond s pos).1 = true := by
  simp only [isASCIIString, collectCodePoints, StringLike.toChars_string,
    StringLike.ofChars_string, String.toList_ofList, List.all_eq_true] at h ⊢
  intro c hc
  exact h c (mem_collectWhile cond s.toList pos hc)

private theorem isASCIIString_strictlySplit_loop (s : String) (d : Char)
    (h : isASCIIString s = true) (pos : Nat) (toks : List String)
    (htoks : ∀ t ∈ toks, isASCIIString t = true) :
    ∀ t ∈ (match strictlySplit.whileLoop_3 s d pos toks with
           | .error r => r
           | .ok (_, r) => r), isASCIIString t = true := by
  intro t ht
  rw [strictlySplit.whileLoop_3.eq_def] at ht
  by_cases hlt : pos < s.toList.length
  · simp only [StringLike.toChars_string, hlt, ↓reduceIte] at ht
    have hcw : isASCIIString (collectCodePoints (fun c => c != d) s (pos + 1)).1 = true :=
      isASCIIString_collectCodePoints_fst (fun c => c != d) s (pos + 1) h
    have htoks' : ∀ u ∈ Infra.listAppend toks (collectCodePoints (fun c => c != d) s (pos + 1)).1,
        isASCIIString u = true := by
      intro u hu
      simp only [Infra.listAppend, List.mem_append, List.mem_singleton] at hu
      cases hu with
      | inl hm => exact htoks u hm
      | inr heq => exact heq ▸ hcw
    exact isASCIIString_strictlySplit_loop s d h
      (collectCodePoints (fun c => c != d) s (pos + 1)).2 _ htoks' t ht
  · simp only [StringLike.toChars_string, hlt, ↓reduceIte] at ht
    exact htoks t ht
termination_by s.toList.length - pos
decreasing_by
  have hge := Bikeshed2Lean.collectWhile_ge (fun c => c != d) s.toList (pos + 1)
  simp only [collectCodePoints_snd, StringLike.toChars_string] at *
  omega

theorem isASCIIString_strictlySplit (s : String) (d : Char) (h : isASCIIString s = true) :
    ∀ t ∈ strictlySplit s d, isASCIIString t = true := by
  dsimp only [strictlySplit]
  have hfirst : isASCIIString (collectCodePoints (fun c => c != d) s 0).1 = true :=
    isASCIIString_collectCodePoints_fst (fun c => c != d) s 0 h
  have htoks0 : ∀ t ∈ Infra.listAppend [] (collectCodePoints (fun c => c != d) s 0).1,
      isASCIIString t = true := by
    intro t ht
    simp only [Infra.listAppend, List.nil_append, List.mem_singleton] at ht
    exact ht ▸ hfirst
  have hloop := isASCIIString_strictlySplit_loop s d h
    (collectCodePoints (fun c => c != d) s 0).2
    (Infra.listAppend [] (collectCodePoints (fun c => c != d) s 0).1) htoks0
  cases hres : strictlySplit.whileLoop_3 s d
    (collectCodePoints (fun c => c != d) s 0).2
    (Infra.listAppend [] (collectCodePoints (fun c => c != d) s 0).1) with
  | error r => rw [hres] at hloop; exact hloop
  | ok p => rw [hres] at hloop; exact hloop

/-! ## Polymorphic `Infra.*` Bridge Theorems for `ASCIIString` & `IsomorphicString` -/

private theorem map_dropWhile {α β : Type} (f : α → β) (p : α → Bool) (q : β → Bool)
    (hp : ∀ a, p a = q (f a)) :
    ∀ xs : List α, (Bikeshed2Lean.dropWhile p xs).map f = Bikeshed2Lean.dropWhile q (xs.map f)
  | [] => rfl
  | x :: xs => by
      simp only [Bikeshed2Lean.dropWhile, List.map_cons, hp x]
      split
      · exact map_dropWhile f p q hp xs
      · rfl

private theorem map_trimList {α β : Type} (f : α → β) (p : α → Bool) (q : β → Bool)
    (hp : ∀ a, p a = q (f a)) (xs : List α) :
    (Bikeshed2Lean.trimList p xs).map f = Bikeshed2Lean.trimList q (xs.map f) := by
  simp only [Bikeshed2Lean.trimList, Bikeshed2Lean.dropWhileEnd, List.map_reverse,
    map_dropWhile f p q hp]

private theorem map_collapseRunsAux {α β : Type} (f : α → β) (p : α → Bool) (q : β → Bool)
    (hp : ∀ a, p a = q (f a)) (rep : α) :
    ∀ (inRun : Bool) (xs : List α),
      (Bikeshed2Lean.collapseRunsAux p rep inRun xs).map f =
        Bikeshed2Lean.collapseRunsAux q (f rep) inRun (xs.map f)
  | _, [] => rfl
  | inRun, x :: xs => by
      simp only [Bikeshed2Lean.collapseRunsAux, List.map_cons, hp x]
      split
      · split
        · exact map_collapseRunsAux f p q hp rep true xs
        · simp [map_collapseRunsAux f p q hp rep true xs]
      · simp [map_collapseRunsAux f p q hp rep false xs]

private theorem map_replacePair {α β : Type} [BEq α] [BEq β] (f : α → β) (a b rep : α)
    (heq : ∀ x y : α, (x == y) = (f x == f y)) :
    ∀ xs : List α,
      (Bikeshed2Lean.replacePair a b rep xs).map f =
        Bikeshed2Lean.replacePair (f a) (f b) (f rep) (xs.map f)
  | [] => rfl
  | [_] => rfl
  | x :: y :: rest => by
      simp only [Bikeshed2Lean.replacePair, List.map_cons, heq x a, heq y b]
      split
      · simp [map_replacePair f a b rep heq rest]
      · simp [map_replacePair f a b rep heq (y :: rest)]

private theorem map_collectWhileAux {α β : Type} (f : α → β) (p : α → Bool) (q : β → Bool)
    (hp : ∀ a, p a = q (f a)) (xs : List α) (pos : Nat) (acc : List α) :
    ((Bikeshed2Lean.collectWhileAux p xs pos acc).1.map f,
      (Bikeshed2Lean.collectWhileAux p xs pos acc).2) =
      Bikeshed2Lean.collectWhileAux q (xs.map f) pos (acc.map f) := by
  unfold Bikeshed2Lean.collectWhileAux
  by_cases hlt : pos < xs.length
  · have hlt' : pos < (xs.map f).length := by simpa using hlt
    simp only [hlt, hlt', ↓reduceDIte, List.getElem_map, hp]
    split
    · have ih := map_collectWhileAux f p q hp xs (pos + 1) (acc ++ [xs[pos]])
      simpa [List.map_append] using ih
    · rfl
  · have hlt' : ¬(pos < (xs.map f).length) := by simpa using hlt
    simp only [hlt, hlt', ↓reduceDIte]
termination_by xs.length - pos
decreasing_by omega

private theorem map_collectWhile {α β : Type} (f : α → β) (p : α → Bool) (q : β → Bool)
    (hp : ∀ a, p a = q (f a)) (xs : List α) (pos : Nat) :
    ((Bikeshed2Lean.collectWhile p xs pos).1.map f, (Bikeshed2Lean.collectWhile p xs pos).2) =
      Bikeshed2Lean.collectWhile q (xs.map f) pos :=
  map_collectWhileAux f p q hp xs pos []

private theorem strictlySplit_loop_map_proj {S C : Type} [StringLike S C] [CharLike C]
    (projS : S → String) (projC : C → Char)
    (hto : ∀ s : S, (StringLike.toChars s : List C).map projC = (projS s).toList)
    (hof : ∀ cs : List C, projS (StringLike.ofChars cs) = String.ofList (cs.map projC))
    (hbeq : ∀ x y : C, (x == y) = (projC x == projC y))
    (s : S) (d : C) (pos : Nat) (toks : List S) :
    (match strictlySplit.whileLoop_3 s d pos toks with
     | .error r => r
     | .ok (_, r) => r).map projS =
      match strictlySplit.whileLoop_3 (projS s) (projC d) pos (toks.map projS) with
      | .error r => r
      | .ok (_, r) => r := by
  have hL := strictlySplit.whileLoop_3.eq_def s d pos toks
  have hR := strictlySplit.whileLoop_3.eq_def (projS s) (projC d) pos (toks.map projS)
  rw [hL, hR]
  have hlen : (StringLike.toChars s : List C).length = (projS s).toList.length := by
    rw [← hto s, List.length_map]
  by_cases hlt : pos < (StringLike.toChars s : List C).length
  · have hlt' : pos < (projS s).toList.length := hlen ▸ hlt
    simp only [hlt, hlt', StringLike.toChars_string, ↓reduceIte]
    have hpred : ∀ c : C, (c != d) = (projC c != projC d) := fun c => by simp [bne, hbeq]
    have hcw := map_collectWhile projC (fun c => c != d) (fun c => c != projC d) hpred
      (StringLike.toChars s) (pos + 1)
    rw [hto s] at hcw
    have hfst : projS (collectCodePoints (fun c => c != d) s (pos + 1)).1 =
        (collectCodePoints (fun c => c != projC d) (projS s) (pos + 1)).1 := by
      simp only [collectCodePoints, hof, StringLike.toChars_string, StringLike.ofChars_string]
      exact congrArg String.ofList (congrArg Prod.fst hcw)
    have hsnd : (collectCodePoints (fun c => c != d) s (pos + 1)).2 =
        (collectCodePoints (fun c => c != projC d) (projS s) (pos + 1)).2 := by
      simp only [collectCodePoints_snd, StringLike.toChars_string]
      exact congrArg Prod.snd hcw
    have htoks : (Infra.listAppend toks (collectCodePoints (fun c => c != d) s (pos + 1)).1).map projS =
        Infra.listAppend (toks.map projS)
          (collectCodePoints (fun c => c != projC d) (projS s) (pos + 1)).1 := by
      simp [Infra.listAppend, hfst]
    rw [← hsnd, ← htoks]
    exact strictlySplit_loop_map_proj projS projC hto hof hbeq s d
      (collectCodePoints (fun c => c != d) s (pos + 1)).2
      (Infra.listAppend toks (collectCodePoints (fun c => c != d) s (pos + 1)).1)
  · have hlt' : ¬(pos < (projS s).toList.length) := hlen ▸ hlt
    simp only [hlt, hlt', StringLike.toChars_string, ↓reduceIte]
termination_by (StringLike.toChars s : List C).length - pos
decreasing_by
  have hge := Bikeshed2Lean.collectWhile_ge (fun c => c != d) (StringLike.toChars s) (pos + 1)
  simp only [collectCodePoints_snd] at *
  omega

private theorem strictlySplit_map_proj {S C : Type} [StringLike S C] [CharLike C]
    (projS : S → String) (projC : C → Char)
    (hto : ∀ s : S, (StringLike.toChars s : List C).map projC = (projS s).toList)
    (hof : ∀ cs : List C, projS (StringLike.ofChars cs) = String.ofList (cs.map projC))
    (hbeq : ∀ x y : C, (x == y) = (projC x == projC y))
    (s : S) (d : C) :
    (Infra.strictlySplit s d).map projS = Infra.strictlySplit (projS s) (projC d) := by
  dsimp only [Infra.strictlySplit]
  have hpred : ∀ c : C, (c != d) = (projC c != projC d) := fun c => by simp [bne, hbeq]
  have hcw := map_collectWhile projC (fun c => c != d) (fun c => c != projC d) hpred
    (StringLike.toChars s) 0
  rw [hto s] at hcw
  have hfst : projS (collectCodePoints (fun c => c != d) s 0).1 =
      (collectCodePoints (fun c => c != projC d) (projS s) 0).1 := by
    simp only [collectCodePoints, hof, StringLike.toChars_string, StringLike.ofChars_string]
    exact congrArg String.ofList (congrArg Prod.fst hcw)
  have hsnd : (collectCodePoints (fun c => c != d) s 0).2 =
      (collectCodePoints (fun c => c != projC d) (projS s) 0).2 := by
    simp only [collectCodePoints_snd, StringLike.toChars_string]
    exact congrArg Prod.snd hcw
  have htoks : (Infra.listAppend [] (collectCodePoints (fun c => c != d) s 0).1).map projS =
      Infra.listAppend [] (collectCodePoints (fun c => c != projC d) (projS s) 0).1 := by
    simp [Infra.listAppend, hfst]
  have hloop := strictlySplit_loop_map_proj projS projC hto hof hbeq s d
    (collectCodePoints (fun c => c != d) s 0).2
    (Infra.listAppend [] (collectCodePoints (fun c => c != d) s 0).1)
  rw [hsnd, htoks] at hloop
  cases h1 : strictlySplit.whileLoop_3 s d
      (collectCodePoints (fun c => c != d) s 0).2
      (Infra.listAppend [] (collectCodePoints (fun c => c != d) s 0).1) with
  | error r1 =>
      rw [hsnd] at h1
      rw [h1] at hloop
      cases h2 : strictlySplit.whileLoop_3 (projS s) (projC d)
          (collectCodePoints (fun c => c != projC d) (projS s) 0).2
          (Infra.listAppend [] (collectCodePoints (fun c => c != projC d) (projS s) 0).1) with
      | error r2 => rw [h2] at hloop; exact hloop
      | ok p2 => rw [h2] at hloop; exact hloop
  | ok p1 =>
      rw [hsnd] at h1
      rw [h1] at hloop
      cases h2 : strictlySplit.whileLoop_3 (projS s) (projC d)
          (collectCodePoints (fun c => c != projC d) (projS s) 0).2
          (Infra.listAppend [] (collectCodePoints (fun c => c != projC d) (projS s) 0).1) with
      | error r2 => rw [h2] at hloop; exact hloop
      | ok p2 => rw [h2] at hloop; exact hloop

@[simp] theorem asciiLowerChar_asciiCodePoint_val (c : ASCIICodePoint) :
    (Infra.asciiLowerChar c).val = Infra.asciiLowerChar c.val := by
  simp only [Infra.asciiLowerChar, Infra.isASCIIUpperAlpha, CharLike.toNat_asciiCodePoint,
    CharLike.toNat_char, CharLike.ofNat_asciiCodePoint, CharLike.ofNat_char]
  by_cases hup : 0x0041 ≤ c.val.toNat ∧ c.val.toNat ≤ 0x005A
  · have hcond : (decide (0x0041 ≤ c.val.toNat) && decide (c.val.toNat ≤ 0x005A)) = true := by
      simp [hup]
    simp only [hcond, ↓reduceIte]
    exact ASCIICodePoint.ofNat_val_of_le (c.val.toNat + 32) (by omega)
  · have hcond : (decide (0x0041 ≤ c.val.toNat) && decide (c.val.toNat ≤ 0x005A)) = false := by
      simp; omega
    simp only [hcond, Bool.false_eq_true, ↓reduceIte]

@[simp] theorem asciiLowerChar_isomorphicCodePoint_val (c : IsomorphicCodePoint) :
    (Infra.asciiLowerChar c).val = Infra.asciiLowerChar c.val := by
  simp only [Infra.asciiLowerChar, Infra.isASCIIUpperAlpha, CharLike.toNat_isomorphicCodePoint,
    CharLike.toNat_char, CharLike.ofNat_isomorphicCodePoint, CharLike.ofNat_char]
  by_cases hup : 0x0041 ≤ c.val.toNat ∧ c.val.toNat ≤ 0x005A
  · have hcond : (decide (0x0041 ≤ c.val.toNat) && decide (c.val.toNat ≤ 0x005A)) = true := by
      simp [hup]
    simp only [hcond, ↓reduceIte]
    exact IsomorphicCodePoint.ofNat_val_of_le (c.val.toNat + 32) (by omega)
  · have hcond : (decide (0x0041 ≤ c.val.toNat) && decide (c.val.toNat ≤ 0x005A)) = false := by
      simp; omega
    simp only [hcond, Bool.false_eq_true, ↓reduceIte]

@[simp] theorem asciiUpperChar_asciiCodePoint_val (c : ASCIICodePoint) :
    (Infra.asciiUpperChar c).val = Infra.asciiUpperChar c.val := by
  simp only [Infra.asciiUpperChar, Infra.isASCIILowerAlpha, CharLike.toNat_asciiCodePoint,
    CharLike.toNat_char, CharLike.ofNat_asciiCodePoint, CharLike.ofNat_char]
  by_cases hlo : 0x0061 ≤ c.val.toNat ∧ c.val.toNat ≤ 0x007A
  · have hcond : (decide (0x0061 ≤ c.val.toNat) && decide (c.val.toNat ≤ 0x007A)) = true := by
      simp [hlo]
    simp only [hcond, ↓reduceIte]
    exact ASCIICodePoint.ofNat_val_of_le (c.val.toNat - 32) (by omega)
  · have hcond : (decide (0x0061 ≤ c.val.toNat) && decide (c.val.toNat ≤ 0x007A)) = false := by
      simp; omega
    simp only [hcond, Bool.false_eq_true, ↓reduceIte]

@[simp] theorem asciiUpperChar_isomorphicCodePoint_val (c : IsomorphicCodePoint) :
    (Infra.asciiUpperChar c).val = Infra.asciiUpperChar c.val := by
  simp only [Infra.asciiUpperChar, Infra.isASCIILowerAlpha, CharLike.toNat_isomorphicCodePoint,
    CharLike.toNat_char, CharLike.ofNat_isomorphicCodePoint, CharLike.ofNat_char]
  by_cases hlo : 0x0061 ≤ c.val.toNat ∧ c.val.toNat ≤ 0x007A
  · have hcond : (decide (0x0061 ≤ c.val.toNat) && decide (c.val.toNat ≤ 0x007A)) = true := by
      simp [hlo]
    simp only [hcond, ↓reduceIte]
    exact IsomorphicCodePoint.ofNat_val_of_le (c.val.toNat - 32) (by omega)
  · have hcond : (decide (0x0061 ≤ c.val.toNat) && decide (c.val.toNat ≤ 0x007A)) = false := by
      simp; omega
    simp only [hcond, Bool.false_eq_true, ↓reduceIte]

@[simp] theorem asciiLowercase_asciiString_val (s : ASCIIString) :
    (Infra.asciiLowercase s).val = Infra.asciiLowercase s.val := by
  simp only [Infra.asciiLowercase, StringLike.ofChars_asciiString_val, StringLike.ofChars_string,
    StringLike.toChars_string, List.map_map]
  rw [← StringLike.toChars_asciiString_map_val s, List.map_map]
  congr 1
  apply List.map_congr_left
  intro c _
  exact asciiLowerChar_asciiCodePoint_val c

@[simp] theorem asciiLowercase_isomorphicString_val (s : IsomorphicString) :
    (Infra.asciiLowercase s).val = Infra.asciiLowercase s.val := by
  simp only [Infra.asciiLowercase, StringLike.ofChars_isomorphicString_val, StringLike.ofChars_string,
    StringLike.toChars_string, List.map_map]
  rw [← StringLike.toChars_isomorphicString_map_val s, List.map_map]
  congr 1
  apply List.map_congr_left
  intro c _
  exact asciiLowerChar_isomorphicCodePoint_val c

@[simp] theorem asciiUppercase_asciiString_val (s : ASCIIString) :
    (Infra.asciiUppercase s).val = Infra.asciiUppercase s.val := by
  simp only [Infra.asciiUppercase, StringLike.ofChars_asciiString_val, StringLike.ofChars_string,
    StringLike.toChars_string, List.map_map]
  rw [← StringLike.toChars_asciiString_map_val s, List.map_map]
  congr 1
  apply List.map_congr_left
  intro c _
  exact asciiUpperChar_asciiCodePoint_val c

@[simp] theorem asciiUppercase_isomorphicString_val (s : IsomorphicString) :
    (Infra.asciiUppercase s).val = Infra.asciiUppercase s.val := by
  simp only [Infra.asciiUppercase, StringLike.ofChars_isomorphicString_val, StringLike.ofChars_string,
    StringLike.toChars_string, List.map_map]
  rw [← StringLike.toChars_isomorphicString_map_val s, List.map_map]
  congr 1
  apply List.map_congr_left
  intro c _
  exact asciiUpperChar_isomorphicCodePoint_val c

@[simp] theorem stripNewlines_asciiString_val (s : ASCIIString) :
    (Infra.stripNewlines s).val = Infra.stripNewlines s.val := by
  simp only [Infra.stripNewlines, StringLike.ofChars_asciiString_val, StringLike.ofChars_string,
    StringLike.toChars_string]
  rw [← StringLike.toChars_asciiString_map_val s, List.filter_map]
  rfl

@[simp] theorem stripNewlines_isomorphicString_val (s : IsomorphicString) :
    (Infra.stripNewlines s).val = Infra.stripNewlines s.val := by
  simp only [Infra.stripNewlines, StringLike.ofChars_isomorphicString_val, StringLike.ofChars_string,
    StringLike.toChars_string]
  rw [← StringLike.toChars_isomorphicString_map_val s, List.filter_map]
  rfl

@[simp] theorem normalizeNewlines_asciiString_val (s : ASCIIString) :
    (Infra.normalizeNewlines s).val = Infra.normalizeNewlines s.val := by
  simp only [Infra.normalizeNewlines, StringLike.ofChars_asciiString_val, StringLike.ofChars_string,
    StringLike.toChars_string, CharLike.ofChar_char, CharLike.ofChar_asciiCodePoint, List.map_map]
  have hr : (ASCIICodePoint.ofChar '\r').val = '\r' := by decide
  have hn : (ASCIICodePoint.ofChar '\n').val = '\n' := by decide
  have hrep := map_replacePair ASCIICodePoint.val
    (ASCIICodePoint.ofChar '\r') (ASCIICodePoint.ofChar '\n') (ASCIICodePoint.ofChar '\n')
    ASCIICodePoint.beq_eq (StringLike.toChars s)
  rw [hr, hn, StringLike.toChars_asciiString_map_val s] at hrep
  rw [← hrep, List.map_map]
  congr 1
  apply List.map_congr_left
  intro c _
  simp only [Function.comp_apply, CharLike.toNat_asciiCodePoint, CharLike.toNat_char]
  split
  · exact hn
  · rfl

@[simp] theorem normalizeNewlines_isomorphicString_val (s : IsomorphicString) :
    (Infra.normalizeNewlines s).val = Infra.normalizeNewlines s.val := by
  simp only [Infra.normalizeNewlines, StringLike.ofChars_isomorphicString_val,
    StringLike.ofChars_string, StringLike.toChars_string, CharLike.ofChar_char,
    CharLike.ofChar_isomorphicCodePoint, List.map_map]
  have hr : (IsomorphicCodePoint.ofChar '\r').val = '\r' := by decide
  have hn : (IsomorphicCodePoint.ofChar '\n').val = '\n' := by decide
  have hrep := map_replacePair IsomorphicCodePoint.val
    (IsomorphicCodePoint.ofChar '\r') (IsomorphicCodePoint.ofChar '\n')
    (IsomorphicCodePoint.ofChar '\n') IsomorphicCodePoint.beq_eq (StringLike.toChars s)
  rw [hr, hn, StringLike.toChars_isomorphicString_map_val s] at hrep
  rw [← hrep, List.map_map]
  congr 1
  apply List.map_congr_left
  intro c _
  simp only [Function.comp_apply, CharLike.toNat_isomorphicCodePoint, CharLike.toNat_char]
  split
  · exact hn
  · rfl

@[simp] theorem stripLeadingAndTrailingASCIIWhitespace_asciiString_val (s : ASCIIString) :
    (Infra.stripLeadingAndTrailingASCIIWhitespace s).val =
      Infra.stripLeadingAndTrailingASCIIWhitespace s.val := by
  simp only [Infra.stripLeadingAndTrailingASCIIWhitespace, StringLike.ofChars_asciiString_val,
    StringLike.ofChars_string, StringLike.toChars_string]
  rw [map_trimList ASCIICodePoint.val isASCIIWhitespace isASCIIWhitespace (fun _ => rfl),
    StringLike.toChars_asciiString_map_val s]

@[simp] theorem stripLeadingAndTrailingASCIIWhitespace_isomorphicString_val (s : IsomorphicString) :
    (Infra.stripLeadingAndTrailingASCIIWhitespace s).val =
      Infra.stripLeadingAndTrailingASCIIWhitespace s.val := by
  simp only [Infra.stripLeadingAndTrailingASCIIWhitespace, StringLike.ofChars_isomorphicString_val,
    StringLike.ofChars_string, StringLike.toChars_string]
  rw [map_trimList IsomorphicCodePoint.val isASCIIWhitespace isASCIIWhitespace (fun _ => rfl),
    StringLike.toChars_isomorphicString_map_val s]

@[simp] theorem stripAndCollapseASCIIWhitespace_asciiString_val (s : ASCIIString) :
    (Infra.stripAndCollapseASCIIWhitespace s).val =
      Infra.stripAndCollapseASCIIWhitespace s.val := by
  simp only [Infra.stripAndCollapseASCIIWhitespace, StringLike.ofChars_asciiString_val,
    StringLike.ofChars_string, StringLike.toChars_string, CharLike.ofChar_char,
    CharLike.ofChar_asciiCodePoint, Bikeshed2Lean.collapseRuns]
  have hsp : (ASCIICodePoint.ofChar ' ').val = ' ' := by decide
  rw [map_trimList ASCIICodePoint.val isASCIIWhitespace isASCIIWhitespace (fun _ => rfl),
    map_collapseRunsAux ASCIICodePoint.val isASCIIWhitespace isASCIIWhitespace (fun _ => rfl),
    hsp, StringLike.toChars_asciiString_map_val s]

@[simp] theorem stripAndCollapseASCIIWhitespace_isomorphicString_val (s : IsomorphicString) :
    (Infra.stripAndCollapseASCIIWhitespace s).val =
      Infra.stripAndCollapseASCIIWhitespace s.val := by
  simp only [Infra.stripAndCollapseASCIIWhitespace, StringLike.ofChars_isomorphicString_val,
    StringLike.ofChars_string, StringLike.toChars_string, CharLike.ofChar_char,
    CharLike.ofChar_isomorphicCodePoint, Bikeshed2Lean.collapseRuns]
  have hsp : (IsomorphicCodePoint.ofChar ' ').val = ' ' := by decide
  rw [map_trimList IsomorphicCodePoint.val isASCIIWhitespace isASCIIWhitespace (fun _ => rfl),
    map_collapseRunsAux IsomorphicCodePoint.val isASCIIWhitespace isASCIIWhitespace (fun _ => rfl),
    hsp, StringLike.toChars_isomorphicString_map_val s]

@[simp] theorem strictlySplit_asciiString_map_val (s : ASCIIString) (d : ASCIICodePoint) :
    (Infra.strictlySplit s d).map ASCIIString.val = Infra.strictlySplit s.val d.val :=
  strictlySplit_map_proj ASCIIString.val ASCIICodePoint.val
    StringLike.toChars_asciiString_map_val StringLike.ofChars_asciiString_val
    ASCIICodePoint.beq_eq s d

@[simp] theorem strictlySplit_isomorphicString_map_val (s : IsomorphicString)
    (d : IsomorphicCodePoint) :
    (Infra.strictlySplit s d).map IsomorphicString.val = Infra.strictlySplit s.val d.val :=
  strictlySplit_map_proj IsomorphicString.val IsomorphicCodePoint.val
    StringLike.toChars_isomorphicString_map_val StringLike.ofChars_isomorphicString_val
    IsomorphicCodePoint.beq_eq s d

/-! ## Formal Codec Bijection Theorems -/

/-- `isomorphicEncode` is a left inverse of `isomorphicDecode` on all byte sequences. -/
theorem isomorphicEncode_isomorphicDecode (bs : ByteSequence) :
    isomorphicEncode (isomorphicDecode bs) = bs := by
  simp only [isomorphicEncode, isomorphicDecode, String.toList_ofList, List.map_map]
  induction bs with
  | nil => rfl
  | cons b rest ih =>
      simp only [List.map_cons, Function.comp_apply, Bikeshed2Lean.char_ofNat_uint8_toNat,
        UInt8.ofNat_toNat, ih]

/-- `isomorphicDecode` is a left inverse of `isomorphicEncode` on all `IsomorphicString`s. -/
theorem isomorphicDecode_isomorphicEncode (s : IsomorphicString) :
    isomorphicDecode (isomorphicEncode s) = s := by
  apply IsomorphicString.ext
  have hv := s.valid
  simp only [isIsomorphicString, StringLike.toChars_string, CharLike.toNat_char,
    List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hv
  simp only [isomorphicDecode, isomorphicEncode, List.map_map]
  suffices hmap :
      s.val.toList.map ((fun b => Char.ofNat b.toNat) ∘ fun c => UInt8.ofNat c.toNat) =
        s.val.toList by
    rw [hmap, String.ofList_toList]
  have aux : ∀ cs : List Char, (∀ c ∈ cs, c.toNat ≤ 0xFF) →
      cs.map ((fun b => Char.ofNat b.toNat) ∘ fun c => UInt8.ofNat c.toNat) = cs := by
    intro cs hcs
    induction cs with
    | nil => rfl
    | cons c rest ih =>
        have hle : c.toNat ≤ 0xFF := hcs c (by simp)
        have hu8 : (UInt8.ofNat c.toNat).toNat = c.toNat := by
          rw [UInt8.toNat_ofNat']
          exact Nat.mod_eq_of_lt (by omega)
        simp only [List.map_cons, Function.comp_apply, hu8, Char.ofNat_toNat,
          ih (fun x hx => hcs x (List.mem_cons_of_mem c hx))]
  exact aux s.val.toList (fun c hc => (hv c hc).2)

/-- `asciiEncode` of any `ASCIIString` produces exclusively ASCII bytes (`0x00..0x7F`). -/
theorem asciiEncode_all_isASCIIByte (s : ASCIIString) :
    (asciiEncode s).all isASCIIByte = true := by
  have hv := s.valid
  simp only [isASCIIString, isASCIICodePoint, StringLike.toChars_string, CharLike.toNat_char,
    List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hv
  simp only [asciiEncode, isomorphicEncode, List.all_eq_true, List.mem_map]
  rintro _ ⟨c, hc, rfl⟩
  have hle := (hv c hc).2
  have hu8 : (UInt8.ofNat c.toNat).toNat = c.toNat := by
    rw [UInt8.toNat_ofNat']
    exact Nat.mod_eq_of_lt (by omega)
  simp only [isASCIIByte, Bool.and_eq_true, decide_eq_true_eq, Bikeshed2Lean.uint8_le_iff_toNat, hu8]
  exact ⟨Nat.zero_le _, hle⟩

/-- `asciiDecode` is a left inverse of `asciiEncode` on all `ASCIIString`s. -/
theorem asciiDecode_asciiEncode (s : ASCIIString) :
    asciiDecode (asciiEncode s) (asciiEncode_all_isASCIIByte s) = s := by
  apply ASCIIString.ext
  have h := congrArg IsomorphicString.val (isomorphicDecode_isomorphicEncode s.toIsomorphic)
  simpa [asciiDecode, asciiEncode, ASCIIString.toIsomorphic] using h

/-- `asciiEncode` is a left inverse of `asciiDecode` on all ASCII byte sequences. -/
theorem asciiEncode_asciiDecode (bs : ByteSequence) (h : bs.all isASCIIByte = true) :
    asciiEncode (asciiDecode bs h) = bs := by
  simpa [asciiEncode, asciiDecode] using isomorphicEncode_isomorphicDecode bs

end Infra
