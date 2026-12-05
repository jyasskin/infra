module

public import Bikeshed2Lean
public import Infra.Prelude

/-!
AUTO-GENERATED FILE — DO NOT EDIT DIRECTLY.
Compiled mechanically by `bikeshed2lean.py` from `infra.bs`.
-/

@[expose] public section

namespace Infra

open Bikeshed2Lean

/-- Compiled from `infra.bs`:L845 (`#ascii-byte`). -/
def isASCIIByte (b : UInt8) : Bool :=
  (0x00 ≤ b && b ≤ 0x7F)

def byteLower (b : UInt8) : UInt8 :=
  if 0x41 ≤ b && b ≤ 0x5A then b + 0x20 else b

/-- Compiled from `infra.bs`:L876 (`#byte-lowercase`). -/
def byteLowercase (input : ByteSequence) : ByteSequence :=
  input.map byteLower

def byteUpper (b : UInt8) : UInt8 :=
  if 0x61 ≤ b && b ≤ 0x7A then b - 0x20 else b

/-- Compiled from `infra.bs`:L879 (`#byte-uppercase`). -/
def byteUppercase (input : ByteSequence) : ByteSequence :=
  input.map byteUpper

/-- Compiled from `infra.bs`:L882 (`#byte-case-insensitive`). -/
def isByteCaseInsensitive (A : ByteSequence) (B : ByteSequence) : Bool :=
  ((byteLowercase A) == (byteLowercase B))

/-- Compiled from `infra.bs`:L892 (`#byte-sequence-prefix`). -/
def isByteSequencePrefix (potentialPrefix : ByteSequence) (input : ByteSequence) : Bool :=
  let i := 0
  let rec whileLoop_1 (i_l : Nat) : Bool :=
    if (i_l ≥ (Infra.byteSequenceLength potentialPrefix)) then
      true
    else
      if (i_l ≥ (Infra.byteSequenceLength input)) then
        false
      else
        let potentialPrefixByte := (potentialPrefix[i_l]!)
        let inputByte := (input[i_l]!)
        if (potentialPrefixByte != inputByte) then
          false
        else
          let i_2 := (i_l + 1)
          whileLoop_1 i_2
  termination_by (Infra.byteSequenceLength potentialPrefix) - i_l
  decreasing_by all_goals (try simp_all; try omega)
  whileLoop_1 i

/-- Compiled from `infra.bs`:L923 (`#byte-sequence-starts-with`). -/
def byteSequenceStartsWith (input : ByteSequence) (potentialPrefix : ByteSequence) : Bool :=
  isByteSequencePrefix potentialPrefix input

/-- Compiled from `infra.bs`:L927 (`#byte-less-than`). -/
def isByteLessThan (a : ByteSequence) (b : ByteSequence) : Bool :=
  if isByteSequencePrefix b a then
    false
  else
    if isByteSequencePrefix a b then
      true
    else
      let n := (Bikeshed2Lean.firstDiffIndex a b)
      if ((a[n]!) < (b[n]!)) then
        true
      else
        false

/-- Compiled from `infra.bs`:L985 (`#leading-surrogate`). -/
def isLeadingSurrogate {C : Type} [CharLike C] (c : C) : Bool :=
  (0xD800 ≤ CharLike.toNat c && CharLike.toNat c ≤ 0xDBFF)

/-- Compiled from `infra.bs`:L988 (`#trailing-surrogate`). -/
def isTrailingSurrogate {C : Type} [CharLike C] (c : C) : Bool :=
  (0xDC00 ≤ CharLike.toNat c && CharLike.toNat c ≤ 0xDFFF)

/-- Compiled from `infra.bs`:L991 (`#surrogate`). -/
def isSurrogate {C : Type} [CharLike C] (c : C) : Bool :=
  isLeadingSurrogate c || isTrailingSurrogate c

/-- Compiled from `infra.bs`:L993 (`#scalar-value`). -/
def isScalarValue {C : Type} [CharLike C] (c : C) : Bool :=
  !(isSurrogate c)

/-- Compiled from `infra.bs`:L995 (`#noncharacter`). -/
def isNoncharacter {C : Type} [CharLike C] (c : C) : Bool :=
  (0xFDD0 ≤ CharLike.toNat c && CharLike.toNat c ≤ 0xFDEF) || CharLike.toNat c == 0xFFFE || CharLike.toNat c == 0xFFFF || CharLike.toNat c == 0x1FFFE || CharLike.toNat c == 0x1FFFF || CharLike.toNat c == 0x2FFFE || CharLike.toNat c == 0x2FFFF || CharLike.toNat c == 0x3FFFE || CharLike.toNat c == 0x3FFFF || CharLike.toNat c == 0x4FFFE || CharLike.toNat c == 0x4FFFF || CharLike.toNat c == 0x5FFFE || CharLike.toNat c == 0x5FFFF || CharLike.toNat c == 0x6FFFE || CharLike.toNat c == 0x6FFFF || CharLike.toNat c == 0x7FFFE || CharLike.toNat c == 0x7FFFF || CharLike.toNat c == 0x8FFFE || CharLike.toNat c == 0x8FFFF || CharLike.toNat c == 0x9FFFE || CharLike.toNat c == 0x9FFFF || CharLike.toNat c == 0xAFFFE || CharLike.toNat c == 0xAFFFF || CharLike.toNat c == 0xBFFFE || CharLike.toNat c == 0xBFFFF || CharLike.toNat c == 0xCFFFE || CharLike.toNat c == 0xCFFFF || CharLike.toNat c == 0xDFFFE || CharLike.toNat c == 0xDFFFF || CharLike.toNat c == 0xEFFFE || CharLike.toNat c == 0xEFFFF || CharLike.toNat c == 0xFFFFE || CharLike.toNat c == 0xFFFFF || CharLike.toNat c == 0x10FFFE || CharLike.toNat c == 0x10FFFF

/-- Compiled from `infra.bs`:L1001 (`#ascii-code-point`). -/
def isASCIICodePoint {C : Type} [CharLike C] (c : C) : Bool :=
  (0x0000 ≤ CharLike.toNat c && CharLike.toNat c ≤ 0x007F)

/-- Compiled from `infra.bs`:L1004 (`#ascii-tab-or-newline`). -/
def isASCIITabOrNewline {C : Type} [CharLike C] (c : C) : Bool :=
  CharLike.toNat c == 0x0009 || CharLike.toNat c == 0x000A || CharLike.toNat c == 0x000D

/-- Compiled from `infra.bs`:L1007 (`#ascii-whitespace`). -/
def isASCIIWhitespace {C : Type} [CharLike C] (c : C) : Bool :=
  CharLike.toNat c == 0x0009 || CharLike.toNat c == 0x000A || CharLike.toNat c == 0x000C || CharLike.toNat c == 0x000D || CharLike.toNat c == 0x0020

/-- Compiled from `infra.bs`:L1026 (`#c0-control`). -/
def isC0Control {C : Type} [CharLike C] (c : C) : Bool :=
  (0x0000 ≤ CharLike.toNat c && CharLike.toNat c ≤ 0x001F)

/-- Compiled from `infra.bs`:L1029 (`#c0-control-or-space`). -/
def isC0ControlOrSpace {C : Type} [CharLike C] (c : C) : Bool :=
  isC0Control c || CharLike.toNat c == 0x0020

/-- Compiled from `infra.bs`:L1032 (`#control`). -/
def isControl {C : Type} [CharLike C] (c : C) : Bool :=
  isC0Control c || (0x007F ≤ CharLike.toNat c && CharLike.toNat c ≤ 0x009F)

/-- Compiled from `infra.bs`:L1035 (`#ascii-digit`). -/
def isASCIIDigit {C : Type} [CharLike C] (c : C) : Bool :=
  (0x0030 ≤ CharLike.toNat c && CharLike.toNat c ≤ 0x0039)

/-- Compiled from `infra.bs`:L1038 (`#ascii-upper-hex-digit`). -/
def isASCIIUpperHexDigit {C : Type} [CharLike C] (c : C) : Bool :=
  isASCIIDigit c || (0x0041 ≤ CharLike.toNat c && CharLike.toNat c ≤ 0x0046)

/-- Compiled from `infra.bs`:L1041 (`#ascii-lower-hex-digit`). -/
def isASCIILowerHexDigit {C : Type} [CharLike C] (c : C) : Bool :=
  isASCIIDigit c || (0x0061 ≤ CharLike.toNat c && CharLike.toNat c ≤ 0x0066)

/-- Compiled from `infra.bs`:L1044 (`#ascii-hex-digit`). -/
def isASCIIHexDigit {C : Type} [CharLike C] (c : C) : Bool :=
  isASCIIUpperHexDigit c || isASCIILowerHexDigit c

/-- Compiled from `infra.bs`:L1047 (`#ascii-upper-alpha`). -/
def isASCIIUpperAlpha {C : Type} [CharLike C] (c : C) : Bool :=
  (0x0041 ≤ CharLike.toNat c && CharLike.toNat c ≤ 0x005A)

/-- Compiled from `infra.bs`:L1050 (`#ascii-lower-alpha`). -/
def isASCIILowerAlpha {C : Type} [CharLike C] (c : C) : Bool :=
  (0x0061 ≤ CharLike.toNat c && CharLike.toNat c ≤ 0x007A)

/-- Compiled from `infra.bs`:L1053 (`#ascii-alpha`). -/
def isASCIIAlpha {C : Type} [CharLike C] (c : C) : Bool :=
  isASCIIUpperAlpha c || isASCIILowerAlpha c

/-- Compiled from `infra.bs`:L1055 (`#ascii-alphanumeric`). -/
def isASCIIAlphanumeric {C : Type} [CharLike C] (c : C) : Bool :=
  isASCIIDigit c || isASCIIAlpha c

/-- Compiled from `infra.bs`:L1095 (`#ascii-string`). -/
def isASCIIString {S : Type} {C : Type} [StringLike S C] [CharLike C] (s : S) : Bool :=
  (StringLike.toChars s).all (fun c => isASCIICodePoint c)

/-- Refinement type compiled from `infra.bs`:L1095 (`#ascii-string`). -/
structure ASCIIString where
  val : String
  valid : isASCIIString val = true := by decide

@[ext] theorem ASCIIString.ext {a b : ASCIIString} (h : a.val = b.val) : a = b := by
  cases a; cases b; cases h; rfl

instance : DecidableEq ASCIIString := fun a b =>
  match decEq a.val b.val with
  | isTrue h => isTrue (by cases a; cases b; cases h; rfl)
  | isFalse h => isFalse (fun heq => h (congrArg ASCIIString.val heq))

instance : Repr ASCIIString where
  reprPrec s prec := reprPrec s.val prec

instance : Coe ASCIIString String := ⟨ASCIIString.val⟩

def ASCIIString.of? (v : String) : Option ASCIIString :=
  if h : isASCIIString v = true then some ⟨v, h⟩ else none

@[simp] def ASCIIString.toList (s : ASCIIString) : List Char :=
  s.val.toList

/-- Compiled from `infra.bs`:L1098 (`#isomorphic-string`). -/
def isIsomorphicString {S : Type} {C : Type} [StringLike S C] [CharLike C] (s : S) : Bool :=
  (StringLike.toChars s).all (fun c => (0x0000 ≤ CharLike.toNat c && CharLike.toNat c ≤ 0x00FF))

/-- Refinement type compiled from `infra.bs`:L1098 (`#isomorphic-string`). -/
structure IsomorphicString where
  val : String
  valid : isIsomorphicString val = true := by decide

@[ext] theorem IsomorphicString.ext {a b : IsomorphicString} (h : a.val = b.val) : a = b := by
  cases a; cases b; cases h; rfl

instance : DecidableEq IsomorphicString := fun a b =>
  match decEq a.val b.val with
  | isTrue h => isTrue (by cases a; cases b; cases h; rfl)
  | isFalse h => isFalse (fun heq => h (congrArg IsomorphicString.val heq))

instance : Repr IsomorphicString where
  reprPrec s prec := reprPrec s.val prec

instance : Coe IsomorphicString String := ⟨IsomorphicString.val⟩

def IsomorphicString.of? (v : String) : Option IsomorphicString :=
  if h : isIsomorphicString v = true then some ⟨v, h⟩ else none

@[simp] def IsomorphicString.toList (s : IsomorphicString) : List Char :=
  s.val.toList

/-- Compiled from `infra.bs`:L948 (`#isomorphic-decode`). -/
def isomorphicDecode (input : ByteSequence) : IsomorphicString :=
  ⟨String.ofList (input.map (fun b => Char.ofNat b.toNat)), by
    simp only [isIsomorphicString, Bikeshed2Lean.StringLike.toChars_string, String.toList_ofList, List.all_eq_true, List.mem_map, Bikeshed2Lean.CharLike.toNat_char, Bool.and_eq_true, decide_eq_true_eq]
    rintro _ ⟨_b, _, rfl⟩
    rw [Bikeshed2Lean.char_ofNat_uint8_toNat]
    have := _b.toNat_lt
    omega⟩

/-- Compiled from `infra.bs`:L1101 (`#scalar-value-string`). -/
def isScalarValueString (s : JSString) : Bool :=
  (StringLike.toChars s).all (fun c => isScalarValue c)

/-- Compiled from `infra.bs`:L1112 (`#javascript-string-convert`). -/
def convertToScalarValueString (s : JSString) : String :=
  String.ofList ((StringLike.toChars s).map (fun c => if isSurrogate c then Char.ofNat 0xFFFD else Char.ofNat (CharLike.toNat c)))

/-- Compiled from `infra.bs`:L1146 (`#code-unit-prefix`). -/
def isCodeUnitPrefix (potentialPrefix : JSString) (input : JSString) : Bool :=
  let i := 0
  let rec whileLoop_1 (i_l : Nat) : Bool :=
    if (i_l ≥ (Infra.stringLength potentialPrefix)) then
      true
    else
      if (i_l ≥ (Infra.stringLength input)) then
        false
      else
        let potentialPrefixCodeUnit := (potentialPrefix[i_l]!)
        let inputCodeUnit := (input[i_l]!)
        if (potentialPrefixCodeUnit != inputCodeUnit) then
          false
        else
          let i_2 := (i_l + 1)
          whileLoop_1 i_2
  termination_by (Infra.stringLength potentialPrefix) - i_l
  decreasing_by all_goals (try simp_all; try omega)
  whileLoop_1 i

/-- Compiled from `infra.bs`:L1179 (`#string-starts-with`). -/
def stringStartsWith (input : JSString) (potentialPrefix : JSString) : Bool :=
  isCodeUnitPrefix potentialPrefix input

/-- Compiled from `infra.bs`:L1187 (`#code-unit-suffix`). -/
def isCodeUnitSuffix (potentialSuffix : JSString) (input : JSString) : Bool :=
  let i := 1
  let rec whileLoop_1 (i_l : Nat) : Bool :=
    let potentialSuffixIndex : Int := (((Infra.stringLength potentialSuffix) : Int) - (i_l : Int))
    let inputIndex : Int := (((Infra.stringLength input) : Int) - (i_l : Int))
    if (potentialSuffixIndex < 0) then
      true
    else
      if (inputIndex < 0) then
        false
      else
        let potentialSuffixCodeUnit := (potentialSuffix[potentialSuffixIndex.toNat]!)
        let inputCodeUnit := (input[inputIndex.toNat]!)
        if (potentialSuffixCodeUnit != inputCodeUnit) then
          false
        else
          let i_2 := (i_l + 1)
          whileLoop_1 i_2
  termination_by (Infra.stringLength potentialSuffix + 1) - i_l
  decreasing_by all_goals (try simp_all; try omega)
  whileLoop_1 i

/-- Compiled from `infra.bs`:L1224 (`#string-ends-with`). -/
def stringEndsWith (input : JSString) (potentialSuffix : JSString) : Bool :=
  isCodeUnitSuffix potentialSuffix input

/-- Compiled from `infra.bs`:L1234 (`#code-unit-less-than`). -/
def isCodeUnitLessThan (a : JSString) (b : JSString) : Bool :=
  if isCodeUnitPrefix b a then
    false
  else
    if isCodeUnitPrefix a b then
      true
    else
      let n := (Bikeshed2Lean.firstDiffIndex a b)
      if ((a[n]!) < (b[n]!)) then
        true
      else
        false

/-- Compiled from `infra.bs`:L1265 (`#code-unit-substring`). -/
def codeUnitSubstring (start : Nat) (length : Nat) (string : JSString) : JSString :=
  let result : JSString := []
  let forRes_3 := Bikeshed2Lean.forEachLoop ((Infra.rangeExclusive start (start + length))) (fun i result_1 =>
    let result_2 := (result_1 ++ [(string[i]!)])
    Bikeshed2Lean.LoopStep.next result_2
  ) result
  match forRes_3 with
  | .error r => r
  | .ok result_4 =>
    result_4

/-- Compiled from `infra.bs`:L1283 (`#code-unit-substring-by-positions`). -/
def codeUnitSubstringByPositions (start : Nat) (end_ : Nat) (string : JSString) : JSString :=
  (codeUnitSubstring start (end_ - start) string)

/-- Compiled from `infra.bs`:L1288 (`#code-unit-substring-to-the-end-of-the-string`). -/
def codeUnitSubstringToEnd (start : Nat) (string : JSString) : JSString :=
  (codeUnitSubstringByPositions start (Infra.stringLength string) string)

/-- Compiled from `infra.bs`:L1303 (`#code-point-substring`). -/
def codePointSubstring {S : Type} {C : Type} [StringLike S C] [CharLike C] (string : S) (start : Nat) (length : Nat) : S :=
  let result : S := StringLike.empty
  let forRes_3 := Bikeshed2Lean.forEachLoop ((Infra.rangeExclusive start (start + length))) (fun i result_1 =>
    let result_2 := (StringLike.push result_1 (((StringLike.toChars string)[i]!)))
    Bikeshed2Lean.LoopStep.next result_2
  ) result
  match forRes_3 with
  | .error r => r
  | .ok result_4 =>
    result_4

/-- Compiled from `infra.bs`:L1321 (`#code-point-substring-by-positions`). -/
def codePointSubstringByPositions {S : Type} {C : Type} [StringLike S C] [CharLike C] (start : Nat) (end_ : Nat) (string : S) : S :=
  (codePointSubstring string start (end_ - start))

/-- Compiled from `infra.bs`:L1326 (`#code-point-substring-to-the-end-of-the-string`). -/
def codePointSubstringToEnd {S : Type} {C : Type} [StringLike S C] [CharLike C] (start : Nat) (string : S) : S :=
  (codePointSubstringByPositions start (Infra.stringCodePointLength string) string)

/-- Compiled from `infra.bs`:L1345 (`#isomorphic-encode`). -/
def isomorphicEncode (input : IsomorphicString) : ByteSequence :=
  input.val.toList.map (fun c => UInt8.ofNat c.toNat)

def asciiLowerChar {C : Type} [CharLike C] (c : C) : C :=
  if isASCIIUpperAlpha c then CharLike.ofNat (CharLike.toNat c + 32) else c

/-- Compiled from `infra.bs`:L1357 (`#ascii-lowercase`). -/
def asciiLowercase {S : Type} {C : Type} [StringLike S C] [CharLike C] (s : S) : S :=
  StringLike.ofChars ((StringLike.toChars s).map asciiLowerChar)

def asciiUpperChar {C : Type} [CharLike C] (c : C) : C :=
  if isASCIILowerAlpha c then CharLike.ofNat (CharLike.toNat c - 32) else c

/-- Compiled from `infra.bs`:L1360 (`#ascii-uppercase`). -/
def asciiUppercase {S : Type} {C : Type} [StringLike S C] [CharLike C] (s : S) : S :=
  StringLike.ofChars ((StringLike.toChars s).map asciiUpperChar)

/-- Compiled from `infra.bs`:L1365 (`#ascii-case-insensitive`). -/
def isASCIICaseInsensitive {S : Type} {C : Type} [StringLike S C] [CharLike C] (A : S) (B : S) : Bool :=
  ((asciiLowercase A) == (asciiLowercase B))

/-- Compiled from `infra.bs`:L1370 (`#ascii-encode`). -/
def asciiEncode (input : ASCIIString) : ByteSequence :=
  (isomorphicEncode (⟨(input).val, by have _h_ref := (input).valid; simp only [isASCIIString, isIsomorphicString, isASCIICodePoint, Bikeshed2Lean.StringLike.toChars_string, Bikeshed2Lean.CharLike.toNat_char, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at _h_ref ⊢; intro _c _hc; have := _h_ref _c _hc; omega⟩ : IsomorphicString))

/-- Compiled from `infra.bs`:L1378 (`#ascii-decode`). -/
def asciiDecode (input : ByteSequence) (h_assert_1 : input.all isASCIIByte = true) : ASCIIString :=
  ⟨((isomorphicDecode input)).val, by simp only [isomorphicDecode, isASCIIByte, isASCIIString, isASCIICodePoint, Bikeshed2Lean.StringLike.toChars_string, Bikeshed2Lean.CharLike.toNat_char, String.toList_ofList, List.all_eq_true, List.mem_map, Bikeshed2Lean.uint8_le_iff_toNat, Bool.and_eq_true, decide_eq_true_eq] at h_assert_1 ⊢; rintro _ ⟨_b, _hb, rfl⟩; rw [Bikeshed2Lean.char_ofNat_uint8_toNat]; have _h := h_assert_1 _b _hb; simp at _h; omega⟩

/-- Compiled from `infra.bs`:L1395 (`#strip-newlines`). -/
def stripNewlines {S : Type} {C : Type} [StringLike S C] [CharLike C] (s : S) : S :=
  StringLike.ofChars ((StringLike.toChars s).filter (fun c => !(CharLike.toNat c == 0x000A || CharLike.toNat c == 0x000D)))

/-- Compiled from `infra.bs`:L1398 (`#normalize-newlines`). -/
def normalizeNewlines {S : Type} {C : Type} [StringLike S C] [CharLike C] (s : S) : S :=
  StringLike.ofChars ((Bikeshed2Lean.replacePair (CharLike.ofChar '\r') (CharLike.ofChar '\n') (CharLike.ofChar '\n') (StringLike.toChars s)).map (fun c => if CharLike.toNat c == 0x000D then (CharLike.ofChar '\n') else c))

/-- Compiled from `infra.bs`:L1402 (`#strip-leading-and-trailing-ascii-whitespace`). -/
def stripLeadingAndTrailingASCIIWhitespace {S : Type} {C : Type} [StringLike S C] [CharLike C] (s : S) : S :=
  StringLike.ofChars (Bikeshed2Lean.trimList isASCIIWhitespace (StringLike.toChars s))

/-- Compiled from `infra.bs`:L1405 (`#strip-and-collapse-ascii-whitespace`). -/
def stripAndCollapseASCIIWhitespace {S : Type} {C : Type} [StringLike S C] [CharLike C] (s : S) : S :=
  StringLike.ofChars (Bikeshed2Lean.trimList isASCIIWhitespace (Bikeshed2Lean.collapseRuns isASCIIWhitespace (CharLike.ofChar ' ') (StringLike.toChars s)))

/-- Compiled from `infra.bs`:L1414 (`#collect-a-sequence-of-code-points`). -/
def collectCodePoints {S : Type} {C : Type} [StringLike S C] (condition : C → Bool) (input : S) (position : Nat) : S × Nat :=
  let _cw := Bikeshed2Lean.collectWhile (condition) (StringLike.toChars input) position
  (StringLike.ofChars _cw.1, _cw.2)

@[simp] theorem collectCodePoints_snd {S : Type} {C : Type} [StringLike S C] (condition : C → Bool) (input : S) (position : Nat) :
    (collectCodePoints condition input position).2 = (Bikeshed2Lean.collectWhile (condition) (StringLike.toChars input) position).2 := rfl

/-- Compiled from `infra.bs`:L1443 (`#skip-ascii-whitespace`). -/
def skipASCIIWhitespace {S : Type} {C : Type} [StringLike S C] [CharLike C] (input : S) (position : Nat) : Nat :=
  let position_1 := (collectCodePoints (isASCIIWhitespace) input position).2
  position_1

@[simp] theorem skipASCIIWhitespace_eq {S : Type} {C : Type} [StringLike S C] [CharLike C] (input : S) (position : Nat) :
    skipASCIIWhitespace input position = (Bikeshed2Lean.collectWhile (isASCIIWhitespace) (StringLike.toChars input) position).2 := rfl

/-- Compiled from `infra.bs`:L1450 (`#strictly-split`). -/
def strictlySplit {S : Type} {C : Type} [StringLike S C] [CharLike C] (input : S) (delimiter : C) : List S :=
  let position := 0
  let tokens := []
  let (token, position_1) := collectCodePoints (fun c => c != delimiter) input position
  let tokens_2 := Infra.listAppend tokens token
  let rec whileLoop_3 (position_l : Nat) tokens_l : Except (List S) _ :=
    if (position_l < (StringLike.toChars input).length) then
      let position_4 := position_l + 1
      let cw_7 := collectCodePoints (fun c => c != delimiter) input position_4
      let token_5 := cw_7.1
      let position_6 := cw_7.2
      have _h_cw_ge_8 : position_4 ≤ position_6 := Bikeshed2Lean.collectWhile_ge (fun c => c != delimiter) (StringLike.toChars input) position_4
      let tokens_9 := Infra.listAppend tokens_l token_5
      whileLoop_3 position_6 tokens_9
    else
      Except.ok (position_l, tokens_l)
  termination_by (StringLike.toChars input).length - position_l
  decreasing_by all_goals (try dsimp +zetaDelta at *; try omega)
  let whileRes_10 := whileLoop_3 position_1 tokens_2
  match whileRes_10 with
  | .error r => r
  | .ok (_, tokens_12) =>
    tokens_12

/-- Compiled from `infra.bs`:L1493 (`#split-on-ascii-whitespace`). -/
def splitOnASCIIWhitespace {S : Type} {C : Type} [StringLike S C] [CharLike C] (input : S) : List S :=
  let position := 0
  let tokens := []
  let position_1 := skipASCIIWhitespace input position
  let rec whileLoop_2 (position_l : Nat) tokens_l (_h_skip_inv : ∀ h : position_l < (StringLike.toChars input).length, (isASCIIWhitespace) ((StringLike.toChars input)[position_l]) = false) : Except (List S) _ :=
    if _h_while : (position_l < (StringLike.toChars input).length) then
      let cw_4 := collectCodePoints (fun c => !(isASCIIWhitespace c)) input position_l
      let token := cw_4.1
      let position_3 := cw_4.2
      have _h_cw_ge_5 : position_l ≤ position_3 := Bikeshed2Lean.collectWhile_ge (fun c => !(isASCIIWhitespace c)) (StringLike.toChars input) position_l
      have _h_cw_gt_6 : position_l < position_3 := Bikeshed2Lean.collectWhile_gt_of_pred (fun c => !(isASCIIWhitespace c)) (StringLike.toChars input) position_l _h_while (by simp [_h_skip_inv _h_while])
      let tokens_7 := Infra.listAppend tokens_l token
      let position_8 := skipASCIIWhitespace input position_3
      have _h_cw_ge_9 : position_3 ≤ position_8 := Bikeshed2Lean.collectWhile_ge (isASCIIWhitespace) (StringLike.toChars input) position_3
      whileLoop_2 position_8 tokens_7 (fun h => Bikeshed2Lean.collectWhile_stop (isASCIIWhitespace) (StringLike.toChars input) position_3 h)
    else
      Except.ok (position_l, tokens_l)
  termination_by (StringLike.toChars input).length - position_l
  decreasing_by all_goals (try dsimp +zetaDelta at *; try omega)
  let whileRes_10 := whileLoop_2 position_1 tokens (fun h => Bikeshed2Lean.collectWhile_stop (isASCIIWhitespace) (StringLike.toChars input) position h)
  match whileRes_10 with
  | .error r => r
  | .ok (_, tokens_12) =>
    tokens_12

/-- Compiled from `infra.bs`:L1524 (`#split-on-commas`). -/
def splitOnCommas {S : Type} {C : Type} [StringLike S C] [CharLike C] (input : S) : List S :=
  let position := 0
  let tokens := []
  let rec whileLoop_1 (position_l : Nat) tokens_l : Except (List S) _ :=
    if (position_l < (StringLike.toChars input).length) then
      let cw_3 := collectCodePoints (fun c => CharLike.toNat c != 0x002C) input position_l
      let token := cw_3.1
      let position_2 := cw_3.2
      have _h_cw_ge_4 : position_l ≤ position_2 := Bikeshed2Lean.collectWhile_ge (fun c => CharLike.toNat c != 0x002C) (StringLike.toChars input) position_l
      let token_5 := (stripLeadingAndTrailingASCIIWhitespace token)
      let tokens_6 := Infra.listAppend tokens_l token_5
      if (position_2 < (StringLike.toChars input).length) then
        let position_7 := position_2 + 1
        whileLoop_1 position_7 tokens_6
      else
        whileLoop_1 position_2 tokens_6
    else
      Except.ok (position_l, tokens_l)
  termination_by (StringLike.toChars input).length - position_l
  decreasing_by all_goals (try dsimp +zetaDelta at *; try omega)
  let whileRes_8 := whileLoop_1 position tokens
  match whileRes_8 with
  | .error r => r
  | .ok (_, tokens_10) =>
    tokens_10

/-- Compiled from `infra.bs`:L1568 (`#string-concatenate`). -/
def stringConcatenate {S : Type} {C : Type} [StringLike S C] (list : List S) (separator : Option S := none) : S :=
  if (list.isEmpty) then
    StringLike.empty
  else
    if separator.isNone then
      let separator_1 := (some (StringLike.empty))
      (StringLike.intercalate (separator_1.getD StringLike.empty) list)
    else
      (StringLike.intercalate (separator.getD StringLike.empty) list)

/-- Compiled from `infra.bs`:L1597. -/
inductive Singleton where
  | allowed
  | blocked
  | failure
  | success
  deriving DecidableEq, Repr

/-- Compiled from `infra.bs`:L1710 (`#list-extend`). -/
def listExtend {α : Type} (A : List α) (B : List α) : List α :=
  let forRes_3 := Bikeshed2Lean.forEachLoop (B) (fun item A_1 =>
    let A_2 := Infra.listAppend A_1 item
    Bikeshed2Lean.LoopStep.next A_2
  ) A
  match forRes_3 with
  | .error r => r
  | .ok A_4 =>
    A_4

/-- Compiled from `infra.bs`:L1742 (`#list-remove`). -/
def listRemove {α : Type} (list : List α) (condition : α → Bool) : Bool :=
  let sizeBefore := (Infra.listSize list)
  let list_1 := list.filter (fun x => !(condition x))
  if ((Infra.listSize list_1) < sizeBefore) then
    true
  else
    false

/-- Compiled from `infra.bs`:L1777 (`#list-get-the-indices`). -/
def listIndices {α : Type} (list : List α) : OrderedSet Nat :=
  (Infra.rangeExclusive 0 (Infra.listSize list))

/-- Compiled from `infra.bs`:L1787 (`#list-slice`). -/
def listSlice {α : Type} [Inhabited α] (list : List α) (from_ : Nat := 0) (to : Nat := list.length) : List α :=
  let slice := []
  let forRes_3 := Bikeshed2Lean.forEachLoop ((Infra.rangeExclusive from_ to)) (fun i slice_1 =>
    let slice_2 := Infra.listAppend slice_1 (list[i]!)
    Bikeshed2Lean.LoopStep.next slice_2
  ) slice
  match forRes_3 with
  | .error r => r
  | .ok slice_4 =>
    slice_4

/-- Compiled from `infra.bs`:L1809 (`#list-has-duplicates`). -/
def listHasDuplicates {α : Type} [BEq α] (list : List α) : Bool :=
  let seenItems := []
  let forRes_3 := Bikeshed2Lean.forEachLoop (list) (fun item seenItems_1 =>
    if (seenItems_1.contains item) then
      Bikeshed2Lean.LoopStep.ret (true)
    else
      let seenItems_2 := Infra.listAppend seenItems_1 item
      Bikeshed2Lean.LoopStep.next seenItems_2
  ) seenItems
  match forRes_3 with
  | .error r => r
  | .ok _ =>
    false

/-- Compiled from `infra.bs`:L1828 (`#list-clone`). -/
def listClone {α : Type} [Inhabited α] (list : List α) : List α :=
  (listSlice list)

/-- Compiled from `infra.bs`:L1840 (`#list-reverse`). -/
def listReverse {α : Type} (list : List α) : List α :=
  let reversed := []
  let forRes_3 := Bikeshed2Lean.forEachLoop (list) (fun item reversed_1 =>
    let reversed_2 := ((item) :: reversed_1)
    Bikeshed2Lean.LoopStep.next reversed_2
  ) reversed
  match forRes_3 with
  | .error r => r
  | .ok reversed_4 =>
    reversed_4

/-- Compiled from `infra.bs`:L1878 (`#stack-push`). -/
def stackPush {α : Type} (xs : Stack α) (item : α) : List α :=
  Infra.listAppend xs item

/-- Compiled from `infra.bs`:L1897 (`#queue-enqueue`). -/
def queueEnqueue {α : Type} (xs : Queue α) (item : α) : List α :=
  Infra.listAppend xs item

/-- Compiled from `infra.bs`:L1927 (`#set-append`). -/
def setAppend {α : Type} [BEq α] (set_ : OrderedSet α) (item : α) : OrderedSet α :=
  if (set_.contains item) then
    set_
  else
    let set__1 := Infra.listAppend set_ item
    set__1

/-- Compiled from `infra.bs`:L1918 (`#set-create`). -/
def setCreate {α : Type} [BEq α] (input : List α) : OrderedSet α :=
  let result := []
  let forRes_3 := Bikeshed2Lean.forEachLoop (input) (fun item result_1 =>
    let result_2 := setAppend result_1 item
    Bikeshed2Lean.LoopStep.next result_2
  ) result
  match forRes_3 with
  | .error r => r
  | .ok result_4 =>
    result_4

/-- Compiled from `infra.bs`:L1935 (`#set-extend`). -/
def setExtend {α : Type} [BEq α] (A : OrderedSet α) (B : List α) : OrderedSet α :=
  let forRes_3 := Bikeshed2Lean.forEachLoop (B) (fun item A_1 =>
    let A_2 := setAppend A_1 item
    Bikeshed2Lean.LoopStep.next A_2
  ) A
  match forRes_3 with
  | .error r => r
  | .ok A_4 =>
    A_4

/-- Compiled from `infra.bs`:L1938 (`#set-prepend`). -/
def setPrepend {α : Type} [BEq α] (set_ : OrderedSet α) (item : α) : OrderedSet α :=
  if (set_.contains item) then
    set_
  else
    let set__1 := ((item) :: set_)
    set__1

/-- Compiled from `infra.bs`:L1947 (`#set-replace`). -/
def setReplace {α : Type} [BEq α] (set_ : OrderedSet α) (item : α) (replacement : α) : OrderedSet α :=
  let result := []
  let replaced := false
  let forRes_6 := Bikeshed2Lean.forEachLoop (set_) (fun entry (replaced_1, result_2) =>
    if (entry == item) || (entry == replacement) then
      if (replaced_1 == false) then
        let result_3 := Infra.listAppend result_2 replacement
        let replaced_4 := true
        Bikeshed2Lean.LoopStep.next (replaced_4, result_3)
      else
        Bikeshed2Lean.LoopStep.next (replaced_1, result_2)
    else
      let result_5 := Infra.listAppend result_2 entry
      Bikeshed2Lean.LoopStep.next (replaced_1, result_5)
  ) (replaced, result)
  match forRes_6 with
  | .error r => r
  | .ok (_, result_8) =>
    result_8

/-- Compiled from `infra.bs`:L1989 (`#set-subset`). -/
def isSetSubset {α : Type} [BEq α] (set_ : OrderedSet α) (superset : OrderedSet α) : Bool :=
  (set_).all (fun item => (superset.contains item))

/-- Compiled from `infra.bs`:L1990 (`#set-superset`). -/
def isSetSuperset {α : Type} [BEq α] (superset : OrderedSet α) (set_ : OrderedSet α) : Bool :=
  isSetSubset set_ superset

/-- Compiled from `infra.bs`:L1997 (`#set-unordered-equal`). -/
def isSetUnorderedEqual {α : Type} [BEq α] (A : OrderedSet α) (B : OrderedSet α) : Bool :=
  (isSetSubset A B) && (isSetSuperset A B)

/-- Compiled from `infra.bs`:L2004 (`#set-intersection`). -/
def setIntersection {α : Type} [BEq α] (A : OrderedSet α) (B : OrderedSet α) : OrderedSet α :=
  let set_ := []
  let forRes_3 := Bikeshed2Lean.forEachLoop (A) (fun item set__1 =>
    if (B.contains item) then
      let set__2 := setAppend set__1 item
      Bikeshed2Lean.LoopStep.next set__2
    else
      Bikeshed2Lean.LoopStep.next set__1
  ) set_
  match forRes_3 with
  | .error r => r
  | .ok set__4 =>
    set__4

/-- Compiled from `infra.bs`:L2008 (`#set-union`). -/
def setUnion {α : Type} [BEq α] [Inhabited α] (A : OrderedSet α) (B : OrderedSet α) : OrderedSet α :=
  let set_ := (listClone A)
  let forRes_3 := Bikeshed2Lean.forEachLoop (B) (fun item set__1 =>
    let set__2 := setAppend set__1 item
    Bikeshed2Lean.LoopStep.next set__2
  ) set_
  match forRes_3 with
  | .error r => r
  | .ok set__4 =>
    set__4

/-- Compiled from `infra.bs`:L2012 (`#set-difference`). -/
def setDifference {α : Type} [BEq α] (A : OrderedSet α) (B : OrderedSet α) : OrderedSet α :=
  let set_ := []
  let forRes_3 := Bikeshed2Lean.forEachLoop (A) (fun item set__1 =>
    if !(B.contains item) then
      let set__2 := setAppend set__1 item
      Bikeshed2Lean.LoopStep.next set__2
    else
      Bikeshed2Lean.LoopStep.next set__1
  ) set_
  match forRes_3 with
  | .error r => r
  | .ok set__4 =>
    set__4

/-- Compiled from `infra.bs`:L2058 (`#map-get`). -/
def mapGet {κ : Type} {ν : Type} [BEq κ] (map : OrderedMap κ ν) (key : κ) (default : Option ν := none) : Option ν :=
  if (!(map.any (fun e => e.1 == key))) && (default.isSome) then
    default
  else
    ((map.find? (fun e => e.1 == key)).map Prod.snd)

/-- Compiled from `infra.bs`:L2114 (`#map-size`). -/
def mapSize {κ : Type} {ν : Type} (map : OrderedMap κ ν) : Nat :=
  (Infra.listSize (Infra.mapKeys map))

/-- Compiled from `infra.bs`:L2117 (`#map-is-empty`). -/
def mapIsEmpty {κ : Type} {ν : Type} (map : OrderedMap κ ν) : Bool :=
  ((mapSize map) == 0)

/-- Compiled from `infra.bs`:L2125 (`#map-clone`). -/
def mapClone {κ : Type} {ν : Type} [BEq κ] (map : OrderedMap κ ν) : OrderedMap κ ν :=
  let clone := []
  let forMapRes_3 := Bikeshed2Lean.forEachLoop (map) (fun (key, value) clone_1 =>
    let clone_2 := if clone_1.any (fun e => e.1 == key) then clone_1.map (fun e => if e.1 == key then (key, value) else e) else clone_1 ++ [(key, value)]
    Bikeshed2Lean.LoopStep.next clone_2
  ) clone
  match forMapRes_3 with
  | .error r => r
  | .ok clone_4 =>
    clone_4

/-- Compiled from `infra.bs`:L2559 (`#html-namespace`). -/
def htmlNamespace : String :=
  "http://www.w3.org/1999/xhtml"

/-- Compiled from `infra.bs`:L2561 (`#mathml-namespace`). -/
def mathmlNamespace : String :=
  "http://www.w3.org/1998/Math/MathML"

/-- Compiled from `infra.bs`:L2563 (`#svg-namespace`). -/
def svgNamespace : String :=
  "http://www.w3.org/2000/svg"

/-- Compiled from `infra.bs`:L2565 (`#xlink-namespace`). -/
def xlinkNamespace : String :=
  "http://www.w3.org/1999/xlink"

/-- Compiled from `infra.bs`:L2567 (`#xml-namespace`). -/
def xmlNamespace : String :=
  "http://www.w3.org/XML/1998/namespace"

/-- Compiled from `infra.bs`:L2569 (`#xmlns-namespace`). -/
def xmlnsNamespace : String :=
  "http://www.w3.org/2000/xmlns/"

end Infra

end
