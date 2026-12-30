import AlgebraicFPP.UnitarySingleAngular
import AlgebraicFPP.UnitaryTangentIntertwiner
import AlgebraicFPP.TwoRowContraction

/-! Scalar action and contraction on the compact lowest type of a single block. -/
noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups CategoryTheory
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 3600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open RationalComodule UnitarySection UnitaryMatrixCoordinates.BlockInductionCoordinates
namespace UnitaryMatrixCoordinates
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q}
local notation "K" => AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)
local notation "I" => Fin (p+q)
open UnitaryPieri BilinearCoefficient
local notation "M" => UnitaryMatrixLie p q
local notation "B₀" => ℂ ⊗[ℝ] A
local notation:max "Vᶜ" τ:arg => (Fin (CompactType.dim τ) → ℂ)

theorem single_scalar_type (hc : C.HasStandardCompactTypes)
    (hd : d.IsValid) (h : d.length = 1) :
    let τ := F.compactType d.lowestWeight hd.2.2.2.2.2.2
    ∀ (D : K) (w : Vᶜ τ), typeLie τ D w = d.angularTrace 0 (C.compactMatrixMap D) • w := by
  let τ := F.compactType d.lowestWeight hd.2.2.2.2.2.2
  obtain ⟨v,hv,he⟩ := single_angular_type hc hd h
  have he' (D) : typeLie τ D v = d.angularTrace 0 (C.compactMatrixMap D) • v := he D
  let L := Submodule.span ℂ ({v} : Set (Vᶜ τ))
  have hv' : v ∈ L := Submodule.subset_span (Set.mem_singleton _)
  have hs (D) (w) (hw : w ∈ L) : typeLie τ D w ∈ L := by
    obtain ⟨z,rfl⟩ := Submodule.mem_span_singleton.mp hw
    rw [map_smul,he']
    exact L.smul_mem z (L.smul_mem _ hv')
  intro _ D w
  have hw : w ∈ L := C.compact_generates τ v hv L hv' hs w
  obtain ⟨z,rfl⟩ := Submodule.mem_span_singleton.mp hw
  rw [map_smul,he',smul_comm]

include C in
/-- An infinitesimal compact intertwiner has image in the indicated
rational isotypic space. -/
theorem mem_type_of_intertwiner (X : Representations.{0} P) (δ : CompactType A)
    (f : Vᶜ δ →ₗ[ℂ] X.V)
    (hf : ∀ (D : K) u, f (typeLie δ D u) = X.action (P.inclusion D) (f u)) (u : Vᶜ δ) :
    f u ∈ δ.isotypic X.coaction := by
  letI := R.pair.finite
  letI : FiniteDimensional ℂ (K) :=
    FiniteDimensional.of_injective P.inclusion.toLinearMap R.injective
  letI := δ.action
  letI := X.coaction
  let t : TauCeti.Comodule.Hom ℂ (B₀) (Vᶜ δ) X.V :=
    ⟨f,colinear_of_lieIntertwining_of_connected R.separates
      (CompactFactor.unitary_connected C.compact R.separates) f (by
        intro D y
        exact (hf D y).trans (LinearMap.congr_fun (X.differential D) (f y)))⟩
  exact (le_iSup (fun z : TauCeti.Comodule.Hom ℂ (B₀) (Vᶜ δ) X.V ↦
    LinearMap.range z.toLinearMap) t) ⟨u,rfl⟩

theorem contract_of_scalar {V W : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] {T : Module.End ℂ V} {a : ℂ}
    (h : ∀ u, T u = a • u) (S : Module.End ℂ W)
    (l : Module.Dual ℂ V) (z : V ⊗[ℂ] W) :
    HighestGrade.contract l (tensorAction T S z) =
      a • HighestGrade.contract l z + S (HighestGrade.contract l z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul u w =>
    rw [tensorAction_tmul,map_add,HighestGrade.contract_tmul,HighestGrade.contract_tmul,
      HighestGrade.contract_tmul,h,map_smul,map_smul,smul_assoc]
  | add x y hx hy =>
    simp only [map_add,hx,hy,smul_add]
    abel

end UnitaryMatrixCoordinates

end ClassicalFPP
