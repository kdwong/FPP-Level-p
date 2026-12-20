import ClassicalFPP.RationalFirstLevel

/-! Rational intertwiner spaces with both coactions specified explicitly. -/

noncomputable section
set_option autoImplicit false

namespace ClassicalFPP.RationalComodule

/-- The usual rational intertwiner space, with its source and target
coactions explicit, as in the character-twist arguments of Section 4. -/
abbrev homSpace {A V W : Type*} [AddCommMonoid A] [Module ℂ A] [Coalgebra ℂ A]
    [AddCommMonoid V] [Module ℂ V] [AddCommMonoid W] [Module ℂ W]
    (c : TauCeti.Comodule ℂ A V) (d : TauCeti.Comodule ℂ A W) :=
  @TauCeti.Comodule.Hom ℂ A V W _ _ _ _ _ _ c _ _ d

end ClassicalFPP.RationalComodule
