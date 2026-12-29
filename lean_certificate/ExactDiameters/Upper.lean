module

public import ExactDiameters.ProductChecks
public import ExactDiameters.EndEntries
public import ExactDiameters.SixSeven
public import ExactDiameters.SixEight
public import ExactDiameters.SixNine
public import ExactDiameters.SixTen
public import ExactDiameters.SixEleven
public import ExactDiameters.SixTwelve
public import ExactDiameters.SevenFour
public import ExactDiameters.SevenFive
public import ExactDiameters.SevenSix
public import ExactDiameters.SevenSeven
public import ExactDiameters.EightThree
public import ExactDiameters.EightFour
public import ExactDiameters.EightFive
public import ExactDiameters.BinaryNine
public import ExactDiameters.NineThree
public import ExactDiameters.BinaryTen
public import ExactDiameters.BinaryEleven

/-!
# Coverage of the high-distance cases

For an empty list the coverage claim excludes the tested level directly.
For a nonempty list every matrix passing the distance and parity threshold
must have a representative on the list. Short products close these cases
except in size six modulo ten, where a pair of vanishing entries suffices.
-/
