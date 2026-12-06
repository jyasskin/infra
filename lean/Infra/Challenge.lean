module

public import Infra.Spec

/-!
AUTO-GENERATED FILE — DO NOT EDIT DIRECTLY.
Compiled mechanically by `bikeshed2lean.py` from `infra.bs`.
-/

-- Challenge files intentionally carry `sorry` proof obligations checked by `lake comparator`;
-- silence only `warn.sorry` so package-level `warningAsError = true` still catches other warnings.
set_option warn.sorry false

namespace Infra

public section

/-- Compiled from `infra.bs`:L1104. -/
public theorem isIsomorphicString_of_isASCIIString (s : String) (h : isASCIIString s = true) : isIsomorphicString s = true := by
  sorry

/-- Compiled from `infra.bs`:L1351. -/
public theorem isomorphicEncode_isomorphicDecode (input : ByteSequence) : isomorphicEncode (isomorphicDecode input) = input := by
  sorry

/-- Compiled from `infra.bs`:L1351. -/
public theorem isomorphicDecode_isomorphicEncode (input : IsomorphicString) : isomorphicDecode (isomorphicEncode input) = input := by
  sorry

/-- Compiled from `infra.bs`:L1363. -/
public theorem isASCIIString_asciiLowercase (s : String) (h : isASCIIString s = true) : isASCIIString (asciiLowercase s) = true := by
  sorry

/-- Compiled from `infra.bs`:L1363. -/
public theorem isASCIIString_asciiUppercase (s : String) (h : isASCIIString s = true) : isASCIIString (asciiUppercase s) = true := by
  sorry

/-- Compiled from `infra.bs`:L1390. -/
public theorem asciiEncode_all_isASCIIByte (s : ASCIIString) : (asciiEncode s).all isASCIIByte = true := by
  sorry

/-- Compiled from `infra.bs`:L1390. -/
public theorem asciiDecode_asciiEncode (input : ASCIIString) : asciiDecode (asciiEncode input) (asciiEncode_all_isASCIIByte input) = input := by
  sorry

/-- Compiled from `infra.bs`:L1390. -/
public theorem asciiEncode_asciiDecode (input : ByteSequence) (h_assert_1 : input.all isASCIIByte = true) : asciiEncode (asciiDecode input h_assert_1) = input := by
  sorry

/-- Compiled from `infra.bs`:L1410. -/
public theorem isASCIIString_stripNewlines (s : String) (h : isASCIIString s = true) : isASCIIString (stripNewlines s) = true := by
  sorry

/-- Compiled from `infra.bs`:L1410. -/
public theorem isASCIIString_normalizeNewlines (s : String) (h : isASCIIString s = true) : isASCIIString (normalizeNewlines s) = true := by
  sorry

/-- Compiled from `infra.bs`:L1410. -/
public theorem isASCIIString_stripLeadingAndTrailingASCIIWhitespace (s : String) (h : isASCIIString s = true) : isASCIIString (stripLeadingAndTrailingASCIIWhitespace s) = true := by
  sorry

/-- Compiled from `infra.bs`:L1410. -/
public theorem isASCIIString_stripAndCollapseASCIIWhitespace (s : String) (h : isASCIIString s = true) : isASCIIString (stripAndCollapseASCIIWhitespace s) = true := by
  sorry

/-- Compiled from `infra.bs`:L1491. -/
public theorem isASCIIString_strictlySplit (s : String) (d : Char) (h : isASCIIString s = true) : ∀ t ∈ strictlySplit s d, isASCIIString t = true := by
  sorry

end

end Infra
