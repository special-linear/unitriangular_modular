module

public import ExactDiameters.Products
meta import ExactDiameters.Products

/-!
# Short products for the final representatives

The proofs use native evaluation of `Products.check`. The correctness theorem
for this check is independent of the source of the proposed words.
-/

@[expose] public section

namespace UnitriangularModularDiameter.Exact

set_option autoImplicit false

theorem products_6_mod_7 :
    ShortProducts 5 7 25 (representativeKeys 6 7) :=
  Products.check_sound (by native_decide)

theorem products_6_mod_8 :
    ShortProducts 5 8 28 (representativeKeys 6 8) :=
  Products.check_sound (by native_decide)

theorem products_6_mod_9 :
    ShortProducts 5 9 27 (representativeKeys 6 9) :=
  Products.check_sound (by native_decide)

theorem products_6_mod_10 :
    ShortProducts 5 10 32 (representativeKeys 6 10) :=
  Products.check_sound (by native_decide)

theorem products_6_mod_11 :
    ShortProducts 5 11 30 (representativeKeys 6 11) :=
  Products.check_sound (by native_decide)

theorem products_6_mod_12 :
    ShortProducts 5 12 34 (representativeKeys 6 12) :=
  Products.check_sound (by native_decide)

theorem products_7_mod_7 :
    ShortProducts 6 7 34 (representativeKeys 7 7) :=
  Products.check_sound (by native_decide)

theorem products_8_mod_3 :
    ShortProducts 7 3 32 (representativeKeys 8 3) :=
  Products.check_sound (by native_decide)

theorem products_8_mod_5 :
    ShortProducts 7 5 38 (representativeKeys 8 5) :=
  Products.check_sound (by native_decide)

theorem products_9_mod_3 :
    ShortProducts 8 3 40 (representativeKeys 9 3) :=
  Products.check_sound (by native_decide)

theorem products_10_mod_2 :
    ShortProducts 9 2 53 (representativeKeys 10 2) :=
  Products.check_sound (by native_decide)

theorem products_11_mod_2 :
    ShortProducts 10 2 64 (representativeKeys 11 2) :=
  Products.check_sound (by native_decide)

end UnitriangularModularDiameter.Exact
