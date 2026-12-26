import ClassicalFPP.RationalComoduleHomSpace

/-! The bundled complex vector space of rational intertwiners. -/

noncomputable section
set_option autoImplicit false

namespace ClassicalFPP.RationalComodule

/-- The ordinary complex vector space of rational intertwiners,
with both coactions and the vector-space structure fixed explicitly. -/
def homModule {A V W : Type*} [AddCommMonoid A] [Module ℂ A] [Coalgebra ℂ A]
    [AddCommMonoid V] [Module ℂ V] [AddCommMonoid W] [Module ℂ W]
    (c : TauCeti.Comodule ℂ A V) (d : TauCeti.Comodule ℂ A W) : ModuleCat ℂ := by
  letI := c
  letI := d
  let T := homSpace c d
  letI : AddCommGroup T := Module.addCommMonoidToAddCommGroup ℂ
  exact ModuleCat.of ℂ T

end ClassicalFPP.RationalComodule
