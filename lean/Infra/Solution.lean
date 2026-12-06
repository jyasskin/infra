module

public import Infra.Prelude
public import Infra.Generated
public import Infra.Spec
import Infra.Proofs.Refinements

/-!
# Curated Public Theorems for the WHATWG Infra Standard

Exposes the curated public theorem interface of `Infra` while keeping internal
proof helpers in `Infra.Proofs.*` hidden behind a private `import` (ADR 0010).
-/

namespace Infra

public section

/-! ## `ASCIIString` Preservation Theorems (on `String`) -/

/-- Every `ASCII string` is an `isomorphic string`. -/
theorem isIsomorphicString_of_isASCIIString (s : String) (h : isASCIIString s = true) :
    isIsomorphicString s = true :=
  Infra.Proofs.isIsomorphicString_of_isASCIIString s h

@[simp] theorem isASCIIString_asciiLowercase (s : String) (h : isASCIIString s = true) :
    isASCIIString (asciiLowercase s) = true :=
  Infra.Proofs.isASCIIString_asciiLowercase s h

@[simp] theorem isASCIIString_asciiUppercase (s : String) (h : isASCIIString s = true) :
    isASCIIString (asciiUppercase s) = true :=
  Infra.Proofs.isASCIIString_asciiUppercase s h

theorem isASCIIString_stripNewlines (s : String) (h : isASCIIString s = true) :
    isASCIIString (stripNewlines s) = true :=
  Infra.Proofs.isASCIIString_stripNewlines s h

theorem isASCIIString_normalizeNewlines (s : String) (h : isASCIIString s = true) :
    isASCIIString (normalizeNewlines s) = true :=
  Infra.Proofs.isASCIIString_normalizeNewlines s h

theorem isASCIIString_stripLeadingAndTrailingASCIIWhitespace (s : String)
    (h : isASCIIString s = true) :
    isASCIIString (stripLeadingAndTrailingASCIIWhitespace s) = true :=
  Infra.Proofs.isASCIIString_stripLeadingAndTrailingASCIIWhitespace s h

theorem isASCIIString_stripAndCollapseASCIIWhitespace (s : String)
    (h : isASCIIString s = true) :
    isASCIIString (stripAndCollapseASCIIWhitespace s) = true :=
  Infra.Proofs.isASCIIString_stripAndCollapseASCIIWhitespace s h

theorem isASCIIString_strictlySplit (s : String) (d : Char) (h : isASCIIString s = true) :
    ∀ t ∈ strictlySplit s d, isASCIIString t = true :=
  Infra.Proofs.isASCIIString_strictlySplit s d h

/-! ## Polymorphic `Infra.*` Bridge Theorems for `ASCIIString` & `IsomorphicString` -/

@[simp] theorem asciiLowerChar_asciiCodePoint_val (c : ASCIICodePoint) :
    (Infra.asciiLowerChar c).val = Infra.asciiLowerChar c.val :=
  Infra.Proofs.asciiLowerChar_asciiCodePoint_val c

@[simp] theorem asciiLowerChar_isomorphicCodePoint_val (c : IsomorphicCodePoint) :
    (Infra.asciiLowerChar c).val = Infra.asciiLowerChar c.val :=
  Infra.Proofs.asciiLowerChar_isomorphicCodePoint_val c

@[simp] theorem asciiUpperChar_asciiCodePoint_val (c : ASCIICodePoint) :
    (Infra.asciiUpperChar c).val = Infra.asciiUpperChar c.val :=
  Infra.Proofs.asciiUpperChar_asciiCodePoint_val c

@[simp] theorem asciiUpperChar_isomorphicCodePoint_val (c : IsomorphicCodePoint) :
    (Infra.asciiUpperChar c).val = Infra.asciiUpperChar c.val :=
  Infra.Proofs.asciiUpperChar_isomorphicCodePoint_val c

@[simp] theorem asciiLowercase_asciiString_val (s : ASCIIString) :
    (Infra.asciiLowercase s).val = Infra.asciiLowercase s.val :=
  Infra.Proofs.asciiLowercase_asciiString_val s

@[simp] theorem asciiLowercase_isomorphicString_val (s : IsomorphicString) :
    (Infra.asciiLowercase s).val = Infra.asciiLowercase s.val :=
  Infra.Proofs.asciiLowercase_isomorphicString_val s

@[simp] theorem asciiUppercase_asciiString_val (s : ASCIIString) :
    (Infra.asciiUppercase s).val = Infra.asciiUppercase s.val :=
  Infra.Proofs.asciiUppercase_asciiString_val s

@[simp] theorem asciiUppercase_isomorphicString_val (s : IsomorphicString) :
    (Infra.asciiUppercase s).val = Infra.asciiUppercase s.val :=
  Infra.Proofs.asciiUppercase_isomorphicString_val s

@[simp] theorem stripNewlines_asciiString_val (s : ASCIIString) :
    (Infra.stripNewlines s).val = Infra.stripNewlines s.val :=
  Infra.Proofs.stripNewlines_asciiString_val s

@[simp] theorem stripNewlines_isomorphicString_val (s : IsomorphicString) :
    (Infra.stripNewlines s).val = Infra.stripNewlines s.val :=
  Infra.Proofs.stripNewlines_isomorphicString_val s

@[simp] theorem normalizeNewlines_asciiString_val (s : ASCIIString) :
    (Infra.normalizeNewlines s).val = Infra.normalizeNewlines s.val :=
  Infra.Proofs.normalizeNewlines_asciiString_val s

@[simp] theorem normalizeNewlines_isomorphicString_val (s : IsomorphicString) :
    (Infra.normalizeNewlines s).val = Infra.normalizeNewlines s.val :=
  Infra.Proofs.normalizeNewlines_isomorphicString_val s

@[simp] theorem stripLeadingAndTrailingASCIIWhitespace_asciiString_val (s : ASCIIString) :
    (Infra.stripLeadingAndTrailingASCIIWhitespace s).val =
      Infra.stripLeadingAndTrailingASCIIWhitespace s.val :=
  Infra.Proofs.stripLeadingAndTrailingASCIIWhitespace_asciiString_val s

@[simp] theorem stripLeadingAndTrailingASCIIWhitespace_isomorphicString_val (s : IsomorphicString) :
    (Infra.stripLeadingAndTrailingASCIIWhitespace s).val =
      Infra.stripLeadingAndTrailingASCIIWhitespace s.val :=
  Infra.Proofs.stripLeadingAndTrailingASCIIWhitespace_isomorphicString_val s

@[simp] theorem stripAndCollapseASCIIWhitespace_asciiString_val (s : ASCIIString) :
    (Infra.stripAndCollapseASCIIWhitespace s).val =
      Infra.stripAndCollapseASCIIWhitespace s.val :=
  Infra.Proofs.stripAndCollapseASCIIWhitespace_asciiString_val s

@[simp] theorem stripAndCollapseASCIIWhitespace_isomorphicString_val (s : IsomorphicString) :
    (Infra.stripAndCollapseASCIIWhitespace s).val =
      Infra.stripAndCollapseASCIIWhitespace s.val :=
  Infra.Proofs.stripAndCollapseASCIIWhitespace_isomorphicString_val s

@[simp] theorem strictlySplit_asciiString_map_val (s : ASCIIString) (d : ASCIICodePoint) :
    (Infra.strictlySplit s d).map ASCIIString.val = Infra.strictlySplit s.val d.val :=
  Infra.Proofs.strictlySplit_asciiString_map_val s d

@[simp] theorem strictlySplit_isomorphicString_map_val (s : IsomorphicString)
    (d : IsomorphicCodePoint) :
    (Infra.strictlySplit s d).map IsomorphicString.val = Infra.strictlySplit s.val d.val :=
  Infra.Proofs.strictlySplit_isomorphicString_map_val s d

/-! ## Formal Codec Bijection Theorems -/

/-- `isomorphicEncode` is a left inverse of `isomorphicDecode` on all byte sequences. -/
theorem isomorphicEncode_isomorphicDecode (bs : ByteSequence) :
    isomorphicEncode (isomorphicDecode bs) = bs :=
  Infra.Proofs.isomorphicEncode_isomorphicDecode bs

/-- `isomorphicDecode` is a left inverse of `isomorphicEncode` on all `IsomorphicString`s. -/
theorem isomorphicDecode_isomorphicEncode (s : IsomorphicString) :
    isomorphicDecode (isomorphicEncode s) = s :=
  Infra.Proofs.isomorphicDecode_isomorphicEncode s

/-- `asciiEncode` of any `ASCIIString` produces exclusively ASCII bytes (`0x00..0x7F`). -/
theorem asciiEncode_all_isASCIIByte (s : ASCIIString) :
    (asciiEncode s).all isASCIIByte = true :=
  Infra.Proofs.asciiEncode_all_isASCIIByte s

/-- `asciiDecode` is a left inverse of `asciiEncode` on all `ASCIIString`s. -/
theorem asciiDecode_asciiEncode (s : ASCIIString) :
    asciiDecode (asciiEncode s) (asciiEncode_all_isASCIIByte s) = s :=
  Infra.Proofs.asciiDecode_asciiEncode s

/-- `asciiEncode` is a left inverse of `asciiDecode` on all ASCII byte sequences. -/
theorem asciiEncode_asciiDecode (bs : ByteSequence) (h : bs.all isASCIIByte = true) :
    asciiEncode (asciiDecode bs h) = bs :=
  Infra.Proofs.asciiEncode_asciiDecode bs h

end

end Infra
