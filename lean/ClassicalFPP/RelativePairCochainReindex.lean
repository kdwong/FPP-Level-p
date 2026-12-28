import ClassicalFPP.RelativePairCochainFiltration

noncomputable section

open TauCeti.Comodule

namespace ClassicalFPP.LieCochain

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {B g : Type u} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  [FiniteDimensional ℂ g]
  (H : LieSubalgebra ℂ g) (P : GKCoordinates B g) [P.Presentation] (Q : GKCoordinates B H) [Q.Presentation]
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hi : (H.incl.toLinearMap.rTensor B).comp Q.adjoint.coact = P.adjoint.coact.comp H.incl.toLinearMap)
  (hB : RationalComodule.AlgebraicPointsSeparate B)
  (hinc : H.incl.comp Q.inclusion = P.inclusion)
  (hder : letI := P.adjoint
    ∀ (D : AlgebraicGroupLieAlgebra ℂ B) (x : g),
      coactComponent (tangentFunctional B D) x = ⁅P.inclusion D, x⁆)
  (Y : Representations.{u} P)

local notation "C" => relativePairCochains H P Q hP hi hB hinc hder Y

/-- Reindex relative cochains along equality of their degrees. -/
def relativePairCochainReindex {r s : ℕ} (h : r = s) : C r ≃ₗ[ℂ] C s := by
  subst h
  exact LinearEquiv.refl ℂ (C r)

theorem relativePairCochainReindex_val {r s : ℕ} (h : r = s) (f : C r) :
    (relativePairCochainReindex H P Q hP hi hB hinc hder Y h f).val =
      f.val.domDomCongr (finCongr h) := by
  subst h
  rfl

theorem relativePairCochainReindex_inverse {r s : ℕ} (h : r = s) (f : C r) :
    relativePairCochainReindex H P Q hP hi hB hinc hder Y h.symm
      (relativePairCochainReindex H P Q hP hi hB hinc hder Y h f) = f := by
  subst h
  rfl

theorem relativePairCochainReindex_mem_filtration (L : LieSubalgebra ℂ g)
    {r s : ℕ} (h : r = s) (p : ℕ) (f : C r) :
    relativePairCochainReindex H P Q hP hi hB hinc hder Y h f ∈
        relativePairCochainFiltration H P Q hP hi hB hinc hder Y L s p ↔
      f ∈ relativePairCochainFiltration H P Q hP hi hB hinc hder Y L r p := by
  subst h
  rfl

theorem relativePairCochainFiltration_zero (L : LieSubalgebra ℂ g) (n : ℕ) :
    relativePairCochainFiltration H P Q hP hi hB hinc hder Y L n 0 = ⊤ := by
  apply top_unique
  intro f _ v hv
  exact (Nat.not_lt_zero _ hv).elim

theorem relativePairCochainFiltration_eq_bot_of_gt (L : LieSubalgebra ℂ g)
    {n p : ℕ} (h : n < p) :
    relativePairCochainFiltration H P Q hP hi hB hinc hder Y L n p = ⊥ := by
  apply le_antisymm ?_ bot_le
  intro f hf
  change f = 0
  apply Subtype.ext
  apply AlternatingMap.ext
  intro v
  exact hf v ((outsideCount_le_length L.toSubmodule v).trans_lt h)

variable (hQ : Function.Surjective Q.inclusion)
local notation "d" => relativePairCochainDifferential H P Q hP hi hB hinc hder Y hQ

theorem relativePairCochainReindex_differential {r s : ℕ} (h : r = s) (f : C r) :
    d s (relativePairCochainReindex H P Q hP hi hB hinc hder Y h f) =
      relativePairCochainReindex H P Q hP hi hB hinc hder Y (congrArg Nat.succ h) (d r f) := by
  subst h
  rfl

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
/-- The actual relative coboundaries compose to zero. -/
theorem relativePairCochainDifferential_comp_zero (n : ℕ) : (d (n + 1)).comp (d n) = 0 := by
  have hρ (x y : g) (v : Y.V) : Y.action x (Y.action y v) =
      Y.action ⁅x, y⁆ v + Y.action y (Y.action x v) := by
    have h := LinearMap.congr_fun (Y.action.map_lie x y) v
    change Y.action ⁅x, y⁆ v = Y.action x (Y.action y v) - Y.action y (Y.action x v) at h
    rw [h, sub_add_cancel]
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  exact differential_square_zero Y.action.toLinearMap (LieAlgebra.ad ℂ g).toLinearMap
    (fun x y ↦ (lie_skew y x).symm) hρ (fun x y z ↦ leibniz_lie x y z) n f.val

end ClassicalFPP.LieCochain
