module

public import ExactDiameters.Threshold

/-!
# Final representatives for the upper bounds

The keys are decimal integers in column order. The lists only specify
the matrices to test. Completeness and short products are distinct claims.
-/

@[expose] public section

namespace UnitriangularModularDiameter.Exact

set_option autoImplicit false

/-- A row consists of the matrix size, modulus, decimal key and a proposed
word in signed, one-based generator numbers. -/
def representativeRows (n m : ℕ) : List (ℕ × List String) :=
  let header := toString n ++ " " ++ toString m ++ " "
  ((include_str "certificates/Products.txt").splitOn "\n").filterMap fun line => do
    guard (line.startsWith header)
    let _ :: _ :: key :: letters := line.trimAscii.toString.splitOn " " | none
    return (← key.toNat?, letters)

/-- The coverage statement uses only the keys, independently of the words. -/
def representativeKeys (n m : ℕ) : List ℕ :=
  (representativeRows n m).map Prod.fst

#guard [(6,7,6), (6,8,6), (6,9,4), (6,10,8), (6,11,14), (6,12,3586),
    (7,4,0), (7,5,0), (7,6,0), (7,7,3), (8,3,2), (8,4,0), (8,5,2),
    (9,2,0), (9,3,56), (10,2,1), (11,2,512)].all fun (n,m,count) =>
  let keys := representativeKeys n m
  keys.length == count && keys.all fun a => a < m ^ (n * (n - 1) / 2)

end UnitriangularModularDiameter.Exact
