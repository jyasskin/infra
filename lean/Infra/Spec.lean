module

public import Infra.Prelude
public import Infra.Generated

/-!
# Post-Generated Infra Specification Ergonomics & Refined `StringLike` Instances

Human-authored post-`Infra.Generated` companion module for the compiled proof-carrying
refinement types `Infra.ASCIIString` and `Infra.IsomorphicString` (ADR 0008, ADR 0010).

Contains ONLY:
- `ASCIICodePoint` and `IsomorphicCodePoint` refined code-point types with `CharLike`
  instances, plus lossless `StringLike ASCIIString ASCIICodePoint` and
  `StringLike IsomorphicString IsomorphicCodePoint` instances;
- constructors (`empty`, `Inhabited`, `append`, `ofChar`, `push`, `ofList`, `replaceAt`,
  `intercalate`), coercions (`Coe ASCIIString IsomorphicString`), and checked runtime
  helpers (`asciiDecode?`); and
- definitional `@[simp]` equations and compositional `isASCIIString` / `isASCIICodePoint`
  membership lemmas.

Non-trivial theorem proofs live in `Infra/Proofs/Refinements.lean` and are exposed via
`Infra/Solution.lean`.
-/

namespace Infra

open Bikeshed2Lean

@[expose] public section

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

end

end Infra
