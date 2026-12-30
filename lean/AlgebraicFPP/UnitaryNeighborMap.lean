import AlgebraicFPP.UnitaryOrientationInduction
import AlgebraicFPP.UnitaryBalancedNegative
import AlgebraicFPP.CompactEigenLift

/-! The neighboring compact type and the normalized angular functional on a submodule. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv Matrix
open scoped Classical TensorProduct
set_option quotPrecheck false
set_option autoImplicit false
set_option maxHeartbeats 1401000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace UnitaryMatrixCoordinates.BlockInductionCoordinates
open SectionFour RationalComodule Representations
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q} {B D : Type}
  [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]
  (Q : C.BlockInductionCoordinates d B D)

local notation "I" => Fin (p+q)
local notation "M" => UnitaryMatrixLie p q
open UnitaryDeterminant
variable (k : Fin d.length)
local notation "r" => min (d.block k).topSize (d.block k).bottomSize
local notation "a₀" => paired d Q.order k

variable {b : Fin d.length → Bool} {s : ℂ}
  {X Y Z : Representations.{0} Q.leviPair}

/-- The neighboring coefficient space is functorial even for a
noninjective map. -/
theorem map_neighbor {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {ρ : Q.levi →ₗ⁅ℂ⁆ Module.End ℂ V} {σ : Q.levi →ₗ⁅ℂ⁆ Module.End ℂ W}
    {t : Fin (r) → Fin (r) → V} (ht : Q.NeighborFamily k b s ρ t) (π : V →ₗ[ℂ] W)
    (he : ∀ x u, π (ρ x u) = σ x (π u)) :
    Q.NeighborFamily k b s σ (fun i j ↦ π (t i j)) := by
  refine ⟨?_,?_,?_⟩
  · intro i j l m
    have h := congrArg π (ht.1 i j l m)
    simp only [units,he,map_sub,map_add,Pi.zero_apply,ite_self] at h ⊢
    split_ifs at h ⊢ <;> simpa only [map_smul,map_zero] using h
  · intro i j l m
    have h := congrArg π (ht.2.1 i j l m)
    simp only [units,he,map_sub] at h ⊢
    split_ifs at h ⊢ <;> simpa only [map_smul,map_zero] using h
  intro i j x hx ho
  rw [← he,ht.2.2 i j x hx ho,map_smul]

/-- A nonzero angular vector in a submodule determines a normalized
evaluation, and the corresponding line in that submodule is unique. -/
theorem submodule_angular_evaluation (hd : d.IsValid)
    (hZ : Q.IsPrincipalSeries Z) {V : Type} [AddCommGroup V] [Module ℂ V]
    {ρ : Q.levi →ₗ⁅ℂ⁆ Module.End ℂ V} (ι : V →ₗ[ℂ] Z.V)
    (hι : Function.Injective ι) (hρ : ∀ x u, ι (ρ x u) = Z.action x (ι u))
    {v : V} (hn : v ≠ 0) (hv : Q.AngularVector b ρ v) :
    (∀ w, Q.AngularVector b ρ w → ∃ c : ℂ, w = c • v) ∧
      ∃ f : V →ₗ[ℂ] ℂ, Q.BorelEvaluation ρ f ∧ f v = 1 := by
  have hmap (w : V) (hw : Q.AngularVector b ρ w) :
      Q.AngularVector b Z.action (ι w) := by
    intro x hx
    rw [← hρ,hw x hx,map_smul]
  have hmv := hmap v hv
  have hnv : ι v ≠ 0 := fun he ↦ hn (hι (he.trans (map_zero _).symm))
  constructor
  · intro w hw
    obtain ⟨c,hc⟩ := Q.angular_proportional (d.orient_valid hd b) hZ hnv hmv (hmap w hw)
    exact ⟨c,hι (by rw [map_smul,hc])⟩
  obtain ⟨g,hg,_,hne⟩ := Q.principal_angular_evaluation Z hZ
  have h : g (ι v) ≠ 0 := hne b (d.orient_valid hd b) _ hnv hmv
  refine ⟨(g (ι v))⁻¹ • (g.comp ι),?_,?_⟩
  · intro x y hy u
    simp only [LinearMap.smul_apply,LinearMap.comp_apply,hρ,hg x y hy,smul_eq_mul]
    ring
  simp only [LinearMap.smul_apply,LinearMap.comp_apply,smul_eq_mul,inv_mul_cancel₀ h]

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
