import ClassicalFPP.CompactHighestGrading
import AlgebraicFPP.TrivialIdeal

/-! The compact Levi grading used to detect trivial ideal actions. -/

noncomputable section

open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct

set_option quotPrecheck false
set_option maxHeartbeats 990000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.BottomLayerCartan

attribute [local instance 100] LieRing.ofAssociativeRing

universe u
variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation]
  {D : CompactWeightData P} (C : BottomLayerCartan D Q)


theorem compact_regular_root (a : Module.Dual ℂ D.h)
    (ha : rootSpace D.h (a : D.h → ℂ) ≠ ⊥)
    (he : (a D.positiveElement).re = 0) : a = 0 := by
  by_contra hz
  let w : LieModule.Weight ℂ D.h P.k := ⟨a,ha⟩
  have hw : w.IsNonZero := fun h ↦ hz (DFunLike.coe_injective h)
  exact D.regular ⟨w,by simpa [LieSubalgebra.root] using hw⟩ he

include C in
/-- The compact Cartan contains all eigenvectors on which the real
part of the regular grading is zero. -/
theorem compactCartan_neutral (z : ℂ) (hz : z.re = 0) :
    (ad ℂ P.k (D.positiveElement : P.k)).eigenspace z ≤ D.h.toSubmodule := by
  let E := ad ℂ P.k (D.positiveElement : P.k)
  let V (t : ℂ) := ⨆ a : {a : Module.Dual ℂ D.h // a D.positiveElement = t},
    (rootSpace D.h (a.val : D.h → ℂ)).toSubmodule
  have hle (t : ℂ) : V t ≤ E.eigenspace t := by
    refine iSup_le fun a x hx ↦ Module.End.mem_eigenspace_iff.mpr ?_
    exact (C.compactRootSpace_lie_eq_smul a.val hx D.positiveElement).trans
      (congrArg (fun c : ℂ ↦ c • x) a.property)
  have htop : ⨆ t, V t = ⊤ := by
    apply top_unique
    have hs := congrArg LieSubmodule.toSubmodule (iSup_genWeightSpace_eq_top' ℂ D.h P.k)
    simp only [LieSubmodule.iSup_toSubmodule, LieSubmodule.top_toSubmodule] at hs
    rw [← hs]
    refine iSup_le fun a ↦ ?_
    exact (le_iSup (fun b : {b : Module.Dual ℂ D.h // b D.positiveElement = a D.positiveElement} ↦
      (rootSpace D.h (b.val : D.h → ℂ)).toSubmodule) ⟨a.toLinear, rfl⟩).trans (le_iSup V _)
  have he : V z = E.eigenspace z :=
    congrFun ((E.eigenspaces_iSupIndep.le_iff_eq_of_iSup_eq_top htop).mp hle) z
  change E.eigenspace z ≤ _
  rw [← he]
  refine iSup_le fun a ↦ ?_
  by_cases ha : rootSpace D.h (a.val : D.h → ℂ) = ⊥
  · rw [ha,LieSubmodule.bot_toSubmodule]
    exact bot_le
  have heq := compact_regular_root (D := D) a.val ha (by rw [a.property,hz])
  rw [heq]
  change (rootSpace D.h (0 : D.h → ℂ)).toSubmodule ≤ _
  rw [rootSpace_zero_eq]
  exact le_rfl

variable {L : Type u} [LieRing L] [LieAlgebra ℂ L] (a : L →ₗ⁅ℂ⁆ P.k)
  (ha : Function.Injective a) (i : D.h → L) (hi : ∀ T : D.h, a (i T) = T.val)

local notation "H" => i D.positiveElement
local notation "n₋" => (positiveRootSubalgebra D.h (-D.positiveElement)).comap a
local notation "b₊" => (nonnegativeRootSubalgebra D.h D.positiveElement).comap a

include C ha hi

/-- The negative compact root algebra in any subalgebra containing the
compact Cartan strictly lowers the regular grading. -/
theorem compact_strictLowering :
    (n₋).toSubmodule ≤ HighestVector.below (H) 0 := by
  let A := ad ℂ L (H)
  let E := ad ℂ P.k (D.positiveElement : P.k)
  let S := {t : ℂ | t.re < (0 : ℂ).re}
  have hc (x : L) : a.toLinearMap (A x) = E (a x) := by
    change a ⁅(H),x⁆ = ⁅(D.positiveElement : P.k),a x⁆
    rw [LieHom.map_lie,hi]
  have hs := LieCochain.spanning_eigenspaces_of_injective_intertwiner A E
    a.toLinearMap ha hc (C.compactCartan_ad_isSemisimple D.positiveElement)
  have he := LieCochain.spectralPart_eq_comap_of_injective A E
    a.toLinearMap ha hc hs S
  change (n₋).toSubmodule ≤ ⨆ z ∈ S, A.eigenspace z
  rw [he]
  have hn : (positiveRootSubalgebra D.h (-D.positiveElement)).toSubmodule ≤
      ⨆ z ∈ S, E.eigenspace z := by
    simp only [positiveRootSubalgebra,LieSubmodule.iSup_toSubmodule]
    refine iSup₂_le fun r hr x hx ↦ ?_
    have hs' : r D.positiveElement ∈ S := by
      change (r D.positiveElement).re < 0
      simpa only [map_neg,Complex.neg_re,neg_pos] using hr
    exact Submodule.mem_iSup_of_mem (r D.positiveElement) (Submodule.mem_iSup_of_mem hs'
      (Module.End.mem_eigenspace_iff.mpr (C.compactRootSpace_lie_eq_smul r hx D.positiveElement)))
  exact fun _ hx ↦ hn hx

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [LieRingModule L V]
  [LieModule ℂ L V] [LieModule.IsIrreducible ℂ L V]

/-- If a highest weight vanishes on the Cartan part of an ideal, then
the ideal annihilates the irreducible module. -/
theorem compact_ideal_kills (ζ : Module.Dual ℂ D.h)
    (v : V) (hv : v ≠ 0) (hc : ∀ T : D.h, ⁅i T,v⁆ = ζ T • v)
    (hp : ∀ X : L, a X ∈ positiveRootSubalgebra D.h D.positiveElement → ⁅X,v⁆ = 0)
    (A : LieIdeal ℂ L) (hA : ∀ T : D.h, i T ∈ A → ζ T = 0) :
    ∀ X ∈ A, ∀ w : V, ⁅X,w⁆ = 0 := by
  have hb (x) (hx : x ∈ b₊) : ∃ t : ℂ, ⁅x,v⁆ = t • v := by
    have h := nonnegative_rootSubalgebra_eq_cartan_sup_positive D.h D.positiveElement
      (compact_regular_root (D := D))
    have hx' : a x ∈ (nonnegativeRootSubalgebra D.h D.positiveElement).toSubmodule := hx
    obtain ⟨y,hy,z,hz,he⟩ := Submodule.mem_sup.mp (h ▸ hx')
    let T : D.h := ⟨y,hy⟩
    let xp := x - i T
    have he' : a xp = z := by
      rw [show xp = x - i T from rfl,map_sub,hi,← he]
      exact add_sub_cancel_left _ _
    have hxp := hp xp (by rw [he']; exact hz)
    have hsum : i T + xp = x := by dsimp only [xp]; abel
    exact ⟨ζ T, by rw [← hsum,add_lie,hc,hxp,add_zero]⟩
  have ht : D.h ≤ a.range := fun x hx ↦ ⟨i ⟨x,hx⟩,hi _⟩
  have hs := rootTriangular_comap_sup_eq_top D.h D.positiveElement a ha ht
  let ι : A →ₗ[ℂ] P.k := a.toLinearMap.comp A.toSubmodule.subtype
  have had (x : A) : ι (toEnd ℂ L A (H) x) = ad ℂ P.k (D.positiveElement : P.k) (ι x) := by
    change a ⁅(H),x.val⁆ = ⁅(D.positiveElement : P.k),a x.val⁆
    rw [LieHom.map_lie,hi]
  have heig := LieCochain.spanning_eigenspaces_of_injective_intertwiner (toEnd ℂ L A (H))
    (ad ℂ P.k (D.positiveElement : P.k)) ι (fun _ _ h ↦ Subtype.ext (ha h))
    had (C.compactCartan_ad_isSemisimple D.positiveElement)
  have hz (X : L) (hx : X ∈ A) (z : ℂ) (hz : 0 ≤ z.re)
      (he : ⁅(H),X⁆ = z • X) : ⁅X,v⁆ = 0 := by
    have hm : a X ∈ (ad ℂ P.k (D.positiveElement : P.k)).eigenspace z := by
      apply Module.End.mem_eigenspace_iff.mpr
      change ⁅(D.positiveElement : P.k),a X⁆ = z • a X
      rw [← hi D.positiveElement,← LieHom.map_lie,he,map_smul]
    rcases hz.eq_or_lt with hzero|hpos
    · let T : D.h := ⟨a X,C.compactCartan_neutral z hzero.symm hm⟩
      have heq : i T = X := ha (hi T)
      rw [← heq,hc,hA T (by rwa [heq]),zero_smul]
    exact hp X (C.compactCartan_positive_eigenspace_le z hpos hm)
  exact HighestVector.ideal_kills (H) (n₋) (b₊) hs (C.compact_strictLowering a ha i hi)
    (ζ D.positiveElement) v hv (hc _) hb A heig hz

end ClassicalFPP.BottomLayerCartan
