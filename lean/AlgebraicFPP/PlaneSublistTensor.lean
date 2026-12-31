import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneTensorInclusion

/-! Restriction of the tensor of discrete planes to a sublist. -/
noncomputable section
open Module Representation ClassicalFPP.SpinClifford
open ClassicalFPP.RationalComodule Langlands.RealCoveringGroups TauCeti.Comodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 600000
set_option maxRecDepth 2300
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven

namespace PlaneTensor
open SectionFour.RealPlane OrdinaryInduction
open SectionNine.TypeBD.Matrices.PlaneSigns
variable {r : ℕ} {W : Type} [AddCommGroup W] [Module ℂ W]
  {B l : Type} [CommRing B] [HopfAlgebra ℂ B] [LieRing l] [LieAlgebra ℂ l]
  {P : GKCoordinates B l} [ρ : P.Presentation] {Z : Representations.{0} P}
  {k : Fin r → ℕ} {p : Fin r → l →ₗ⁅ℂ⁆ planeLie}
  {c : Fin r → planeOrthogonalCoordinateAlgebra →ₐc[ℂ] B}
  {χ : GroupLike ℂ B} (T : DiscretePlaneTensorRealization Z k p c χ)

variable {n : ℕ} (b : Fin n ↪ Fin r)
  {B' l' : Type} [CommRing B'] [HopfAlgebra ℂ B'] [LieRing l'] [LieAlgebra ℂ l']
  {P' : GKCoordinates B' l'} [ρ' : P'.Presentation] {Y : Representations.{0} P'}
  {p' : Fin n → l' →ₗ⁅ℂ⁆ planeLie}
  {c' : Fin n → planeOrthogonalCoordinateAlgebra →ₐc[ℂ] B'}
  {χ' : GroupLike ℂ B'} (U : DiscretePlaneTensorRealization Y (k ∘ b) p' c' χ')

abbrev ExteriorIndices := {j : Fin r // j ∉ Set.range b} → Bool × ℕ
abbrev ExteriorSpace := ExteriorIndices b →₀ ℂ

def parts (u : Fin r → Bool × ℕ) : (Fin n → Bool × ℕ) × ExteriorIndices b :=
  (u ∘ b,fun i ↦ u i.val)

theorem parts_inj : Function.Injective (parts b) := by
  intro u v h
  funext j
  by_cases hj : j ∈ Set.range b
  · obtain ⟨i,rfl⟩ := hj
    exact congrFun (congrArg Prod.fst h) i
  exact congrFun (congrArg Prod.snd h) ⟨j,hj⟩

def outside (u : Fin r → Bool × ℕ) : ExteriorSpace b :=
  (Finsupp.basisSingleOne : Basis (ExteriorIndices b) ℂ (ExteriorSpace b)) (parts b u).2

def cutTensor : Z.V →ₗ[ℂ] Y.V ⊗[ℂ] ExteriorSpace b :=
  T.basis.constr ℂ (fun u ↦ U.basis (u ∘ b) ⊗ₜ[ℂ] outside b u)

theorem cutTensor_apply (u : Fin r → Bool × ℕ) :
    cutTensor T b U (T.basis u) = U.basis (u ∘ b) ⊗ₜ[ℂ] outside b u :=
  T.basis.constr_basis ℂ _ u

theorem cutTensor_injective : Function.Injective (cutTensor T b U) := by
  let E := U.basis.tensorProduct ((Finsupp.basisSingleOne : Basis (ExteriorIndices b) ℂ (ExteriorSpace b)))
  let g := E.constr ℂ (fun a ↦ T.basis (Function.invFun (parts b) a))
  have he : g.comp (cutTensor T b U) = LinearMap.id := by
    apply T.basis.ext
    intro u
    rw [LinearMap.comp_apply,cutTensor_apply,LinearMap.id_apply]
    have he : U.basis (u ∘ b) ⊗ₜ[ℂ] outside b u = E (parts b u) :=
      (Basis.tensorProduct_apply _ _ _ _).symm
    rw [he]
    simp only [g,Basis.constr_basis,Function.leftInverse_invFun (parts_inj b) u]
  exact Function.LeftInverse.injective (g := g) (fun v ↦ LinearMap.congr_fun he v)

#print axioms cutTensor_injective
end PlaneTensor
end ClassicalFPP.SectionSeven
