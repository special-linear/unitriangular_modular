module

public import ExactDiameters.ProductChecks
public import ExactDiameters.Common.EndEntries
public import ExactDiameters.Results.SixSeven
public import ExactDiameters.Results.SixEight
public import ExactDiameters.Results.SixNine
public import ExactDiameters.Results.SixTen
public import ExactDiameters.Results.SixEleven
public import ExactDiameters.Results.SixTwelve
public import ExactDiameters.Results.SevenFour
public import ExactDiameters.Results.SevenFive
public import ExactDiameters.Results.SevenSix
public import ExactDiameters.Results.SevenSeven
public import ExactDiameters.Results.EightThree
public import ExactDiameters.Results.EightFour
public import ExactDiameters.Results.EightFive
public import ExactDiameters.Results.BinaryNine
public import ExactDiameters.Results.NineThree
public import ExactDiameters.Results.BinaryTen
public import ExactDiameters.Results.BinaryEleven

/-!
# Coverage of the high-distance cases

For an empty list the coverage claim excludes the tested level directly.
For a nonempty list every matrix passing the distance and parity threshold
must have a representative on the list. Short products close these cases
except in size six modulo ten, where a pair of vanishing entries suffices.
-/
