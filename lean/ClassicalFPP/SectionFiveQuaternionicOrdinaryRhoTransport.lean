import ClassicalFPP.SectionFiveQuaternionicOrdinaryBorel
import ClassicalFPP.SectionFiveQuaternionicOrdinaryCartanHalfSum
import ClassicalFPP.CartanRootHalfSumTransport

/-! The full half-sum on the original quaternionic Cartan. -/

noncomputable section
open Module LieAlgebra LieModule Langlands.RealCoveringGroups
open ClassicalFPP.SectionFour ClassicalFPP.SectionSix
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP

attribute [local instance] LieRing.ofAssociativeRing

private theorem exists_rootEquiv_weight
    {g l : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsKilling ℂ g]
    [LieRing l] [LieAlgebra ℂ l] [FiniteDimensional ℂ l] [IsKilling ℂ l]
    (a : LieSubalgebra ℂ g) [a.IsCartanSubalgebra] [IsTriangularizable ℂ a g]
    (b : LieSubalgebra ℂ l) [b.IsCartanSubalgebra] [IsTriangularizable ℂ b l]
    (c : g ≃ₗ⁅ℂ⁆ l) (hmap : a.map c.toLieHom = b) :
    ∃ r : a.root ≃ b.root, ∀ α : a.root,
      (r α).val.toLinear = (c.ofSubalgebras a b hmap).symm.toLinearEquiv.dualMap α.val.toLinear := by
  obtain ⟨R, _, hspace, _⟩ := Langlands.RootData.exists_rootPairingEquiv_of_lieEquiv a b c hmap
  refine ⟨R.indexEquiv, fun α ↦ ?_⟩
  let e := c.ofSubalgebras a b hmap
  apply LinearMap.ext
  intro Y
  obtain ⟨H, rfl⟩ := e.surjective Y
  change (R.indexEquiv α).val (e H) = α.val (e.symm (e H))
  rw [e.symm_apply_apply]
  obtain ⟨X, hX, hXne⟩ := α.val.exists_ne_zero
  have hcX : c X ≠ 0 := fun h ↦ hXne (c.injective (h.trans c.map_zero.symm))
  have hY := (hspace α X).mpr hX
  have h₁ := IsKilling.lie_eq_smul_of_mem_rootSpace hX H
  have h₂ := IsKilling.lie_eq_smul_of_mem_rootSpace hY (e H)
  apply smul_left_injective ℂ hcX
  exact h₂.symm.trans (((c.map_lie _ _).symm.trans (congrArg c h₁)).trans (c.map_smul _ _))

namespace SectionFive

variable (s m : ℕ)
local notation "ε" => signaturePlaneSign (Fin (s + m)) (Fin s)
local notation "G" => ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε
local notation "A" => Fin m ⊕ (Fin s ⊕ Fin s)
local notation "E" => (quaternionicSymplecticComplexification ε
  (signaturePlaneSign_square _ _)).trans (quaternionicOrdinaryCanonicalLieEquiv s m)
local notation "h" => quaternionicOrdinaryFullCartan s m
local notation "h₀" => minusculeCartan (I := A)
local notation "C" => quaternionicResidualOrdinaryPositiveCartan s m
local notation "e" => quaternionicOrdinaryFullCartanEquiv s m
local notation "F" => (e).symm.toLinearEquiv.dualMap

private local instance : IsKilling ℝ (quaternionicSymplecticRealLie ε) :=
  quaternionicSymplecticRealLie_isKilling ε (signaturePlaneSign_square _ _)
private local instance : IsKilling ℂ G := isKilling_complexification

private theorem root_equiv_exists :
    ∃ r : (h).root ≃ (h₀).root,
      ∀ α : (h).root, (r α).val.toLinear = (F) α.val.toLinear :=
  exists_rootEquiv_weight h h₀ E (quaternionicOrdinaryFullCartan_map s m)

/-- The root bijection induced by the prescribed original Lie equivalence. -/
def quaternionicOrdinaryCartanRootEquiv : (h).root ≃ (h₀).root :=
  (root_equiv_exists s m).choose

theorem quaternionicOrdinaryCartanRootEquiv_weight (α : (h).root) :
    (quaternionicOrdinaryCartanRootEquiv s m α).val.toLinear = (F) α.val.toLinear :=
  (root_equiv_exists s m).choose_spec α

/-- The root bijection preserves evaluations on the specified original Cartan. -/
theorem quaternionicOrdinaryCartanRootEquiv_eval (α : (h).root) (H : h) :
    (quaternionicOrdinaryCartanRootEquiv s m α).val ((e) H) = α.val H := by
  have he := LinearMap.congr_fun (quaternionicOrdinaryCartanRootEquiv_weight s m α) ((e) H)
  change _ = α.val ((e).symm ((e) H)) at he
  exact he.trans (congrArg (fun Y : h ↦ α.val Y) ((e).symm_apply_apply H))

/-- The actual full half-sum is carried to the canonical full half-sum
by the dual of the prescribed Cartan equivalence. -/
theorem quaternionicOrdinaryRho_transport :
    (F) (C).rho = cartanRootHalfSum h₀
      (fun α ↦ 0 < (α.val (quaternionicOrdinaryCanonicalChamberElement s m)).re) := by
  let r := quaternionicOrdinaryCartanRootEquiv s m
  let T := quaternionicOrdinaryFullCartanParameter s m (quaternionicOrdinaryChamberCoordinates s m)
  let T₀ := quaternionicOrdinaryCanonicalChamberElement s m
  have hT : (e) T = T₀ := (e).apply_symm_apply _
  have hv (α : (h).root) : (r α).val T₀ = α.val T := by
    rw [← hT]
    exact quaternionicOrdinaryCartanRootEquiv_eval s m α T
  have ht := cartanRootHalfSum_weightEquiv h h₀ F r
    (quaternionicOrdinaryCartanRootEquiv_weight s m) (fun β ↦ 0 < (β.val T₀).re)
  simp only [hv] at ht
  exact ht

/-- On the original full Cartan, the full positive-root half-sum has
exactly the prescribed signed diagonal coefficients. -/
theorem quaternionicOrdinaryRho_apply (H : h) :
    (C).rho H = ∑ i : A, (quaternionicOrdinaryChamberCoordinates s m i : ℂ) *
      quaternionicOrdinaryCartanCoordinates s m H i := by
  have he := (quaternionicOrdinaryRho_transport s m).trans
    (quaternionicOrdinaryCanonicalChamber_rho s m)
  have hv := LinearMap.congr_fun he ((e) H)
  change (C).rho ((e).symm ((e) H)) = _ at hv
  rw [(e).symm_apply_apply, LinearMap.sum_apply] at hv
  exact hv.trans (Finset.sum_congr rfl (fun i _ ↦ by
    rw [LinearMap.smul_apply, smul_eq_mul, minusculeFullWeightBasis_eval]
    rfl))

end SectionFive
end ClassicalFPP
