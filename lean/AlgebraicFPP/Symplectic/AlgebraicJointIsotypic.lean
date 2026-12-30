import ClassicalFPP.RationalJointIsotypic

/-! Finite joint isotypic intersections for arbitrary separating points. -/

noncomputable section
open Representation WithConv Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option maxRecDepth 3700

namespace ClassicalFPP.SectionFour.AlgebraicProduct

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

open TauCeti.Comodule
variable {A₀ M G H : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [AddCommGroup M] [Module ℂ M] [Group G] [Group H]
  {U W : Type*} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]

local notation "C" => ℂ ⊗[ℝ] A₀

/-- A finite-dimensional representation of each point group determines
a joint isotypic subspace of finite dimension. -/
theorem finite_joint
    (c : RationalRepresentation A₀ M) (hadm : HasFiniteMultiplicities c)
    (ε : G × H →* WithConv (C →ₐ[ℂ] ℂ))
    (hε : SeparatingPointFamily fun k => (ε k).ofConv)
    (τ : Representation ℂ G U) (σ : Representation ℂ H W) :
    FiniteDimensional ℂ ↥(isotypic τ (((pointRepresentation c).comp ε).comp (MonoidHom.inl G H)) ⊓
      isotypic σ (((pointRepresentation c).comp ε).comp (MonoidHom.inr G H))) := by
  have hf (T : Type u) [AddCommGroup T] [Module ℂ T] [FiniteDimensional ℂ T]
      (d : TauCeti.Comodule ℂ C T) : letI := d; letI := c;
        Module.Finite ℂ (Hom ℂ C T M) :=
    finite_hom_finite_source c hadm T d
  let : Module.Finite ℂ
      (IntertwiningMap (jointActionQuotient τ σ) ((pointRepresentation c).comp ε)) :=
    finite_pointHom_of_rational_finiteMultiplicity c ε hε hf _ (jointActionQuotient τ σ)
  exact finite_jointIsotypic_of_quotientMultiplicity τ σ ((pointRepresentation c).comp ε)

end ClassicalFPP.SectionFour.AlgebraicProduct
