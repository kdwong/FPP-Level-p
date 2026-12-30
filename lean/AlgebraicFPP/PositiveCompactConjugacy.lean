import AlgebraicFPP.CartanRootTransport
import AlgebraicFPP.CompactRootSigns

/-! Conjugacy of positive compact Cartans under the real compact group. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups WithConv
open scoped TensorProduct ComplexConjugate
namespace ClassicalFPP.CompactWeightData
set_option autoImplicit false
set_option maxHeartbeats 790000
set_option maxRecDepth 2700

variable {K g : Type} [CommRing K] [HopfAlgebra ℝ K] [LieRing g] [LieAlgebra ℝ g]
  [FiniteDimensional ℝ g] [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  {P : CartanPair K g} {D E : CompactWeightData P}
local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "K₀" => WithConv (K →ₐ[ℝ] ℝ)
local notation "σ" => complexificationConjugation g

private theorem map_cartan (hD : D.HasKillingNorm) (hE : E.HasKillingNorm)
    (F : P.k ≃ₗ⁅ℂ⁆ P.k) (H : D.h) (J : E.h)
    (hH : ∀ a : D.h.root, a.val H ≠ 0) (hJ : ∀ a : E.h.root, a.val J ≠ 0)
    (hc : ⁅F H.val,J.val⁆ = 0) : D.h.map F.toLieHom = E.h := by
  have hy : F H.val ∈ E.h := (E.centralizer hE J hJ _).mpr (by
    rw [← lie_skew J.val (F H.val),hc,neg_zero])
  have hz : F.symm J.val ∈ D.h := (D.centralizer hD H hH _).mpr (by
    apply F.injective
    change F ⁅H.val,F.symm J.val⁆ = F 0
    rw [LieEquiv.map_lie,LieEquiv.apply_symm_apply,hc,map_zero])
  ext x
  rw [LieSubalgebra.mem_map]
  constructor
  · rintro ⟨v,hv,rfl⟩
    apply (E.centralizer hE J hJ _).mpr
    have he := congrArg F (D.compact_commute hD ⟨_,hz⟩ ⟨v,hv⟩)
    change F ⁅F.symm J.val,v⁆ = F 0 at he
    rw [LieEquiv.map_lie,LieEquiv.apply_symm_apply,map_zero] at he
    exact he
  · intro hx
    refine ⟨F.symm x,(D.centralizer hD H hH _).mpr ?_,F.apply_symm_apply x⟩
    apply F.injective
    change F ⁅H.val,F.symm x⁆ = F 0
    rw [LieEquiv.map_lie,LieEquiv.apply_symm_apply,map_zero]
    exact E.compact_commute hE ⟨_,hy⟩ ⟨_,hx⟩

private theorem real_eigenvalue (a : E.h.root) {Y : E.h} (hi : σ Y.val.val = -Y.val.val)
    {v : P.k} (hv : v ∈ rootSpace E.h (a.val : E.h → ℂ)) :
    ⁅Y.val.val,v.val⁆ = ((a.val Y).re : ℂ) • v.val := by
  rw [Complex.conj_eq_iff_re.mp (E.imaginary_root_real a hi)]
  exact congrArg Subtype.val (E.imaginary_action hv hi)

private theorem real_part_ne (a : E.h.root) {Y : E.h} (hi : σ Y.val.val = -Y.val.val)
    (h : a.val Y ≠ 0) : (a.val Y).re ≠ 0 := by
  intro he
  apply h
  rw [← Complex.conj_eq_iff_re.mp (E.imaginary_root_real a hi),he,Complex.ofReal_zero]

/-- The two compact Cartans, together with the chosen positive roots, are
conjugate by an actual point of the compact real group. -/
theorem conjugacy (hP : P.CompactOrbits) (hD : D.HasKillingNorm) (hE : E.HasKillingNorm) :
    ∃ (k : K₀) (C : CartanTransport D.h E.h), C.F = P.compactAd k ∧
      C.Positive D.positiveElement E.positiveElement := by
  obtain ⟨H,hi,hH,ht⟩ := D.chamber hD
  obtain ⟨J,hj,hJ,hu⟩ := E.chamber hE
  obtain ⟨k,hm⟩ := hP.exists_maximal H.val.val J.val.val
  have hy : σ (P.pointAd k H.val.val) = -P.pointAd k H.val.val := by
    rw [hP.real,hi,map_neg]
  have hc : ⁅P.compactAd k H.val,J.val⁆ = 0 := by
    apply Subtype.ext
    change ⁅(P.compactAd k H.val).val,J.val.val⁆ = 0
    rw [P.compactAd_apply]
    exact hm.commute hP (P.pointAd_compact k H.val) J.val.property hy hj
  have he := map_cartan hD hE (P.compactAd k) H J hH hJ hc
  let C : CartanTransport D.h E.h := {
    F := P.compactAd k
    e := (P.compactAd k).ofSubalgebras _ _ he
    eq := fun T ↦ LieEquiv.ofSubalgebras_apply _ _ _ _ T }
  refine ⟨k,C,rfl,fun a ↦ ?_⟩
  let b := C.root a
  have ev : (C.e H).val.val = P.pointAd k H.val.val := by
    rw [C.eq]
    exact P.compactAd_apply k H.val
  have hi' : σ (C.e H).val.val = -(C.e H).val.val := by rw [ev,hy]
  have eb : b.val (C.e H) = a.val H := congrArg a.val (C.e.symm_apply_apply H)
  have hb : b.val (C.e H) ≠ 0 := by rw [eb]; exact hH a
  obtain ⟨v,hv,h0⟩ := b.val.exists_ne_zero
  have hv' : v.val ≠ 0 := fun e ↦ h0 (Subtype.ext e)
  have he₁ := real_eigenvalue (E := E) b hi' hv
  rw [ev] at he₁
  have hs := hm.sign hP hy hj v.property hv'
    (real_part_ne (E := E) b hi' hb) (real_part_ne (E := E) b hj (hJ b)) he₁
    (real_eigenvalue (E := E) b hj hv)
  rw [eb,ht,hu] at hs
  simpa only [mul_pos_iff_of_pos_left (show (0:ℝ) < 2 by norm_num)] using hs

end ClassicalFPP.CompactWeightData
