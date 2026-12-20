import ClassicalFPP.SectionFourCentralCommonCartan
import ClassicalFPP.SectionFourOriginalInvariantForm
import ClassicalFPP.RootEquivOfCartanEquality

/-! The original full roots in the actual central common Cartan. -/

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

private theorem comap_map_coordinates
    {V W : Type*} [LieRing V] [LieAlgebra ℂ V] [LieRing W] [LieAlgebra ℂ W]
    (D : LieSubalgebra ℂ W) (e f : V ≃ₗ⁅ℂ⁆ W) :
    (D.comap e.toLieHom).map (e.trans f.symm).toLieHom = D.comap f.toLieHom := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    change e x ∈ D at hx
    change f (f.symm (e x)) ∈ D
    simpa only [f.apply_symm_apply] using hx
  · intro hy
    change f y ∈ D at hy
    refine ⟨e.symm (f y), ?_, ?_⟩
    · change e (e.symm (f y)) ∈ D
      simpa only [e.apply_symm_apply] using hy
    · change f.symm (e (e.symm (f y))) = y
      rw [e.apply_symm_apply, f.symm_apply_apply]

/-- A complex Lie equivalence carrying one Cartan to another transports
the actual roots, their evaluations and their root spaces together. -/
theorem exists_rootEquiv_with_weights
    {V : Type*} [LieRing V] [LieAlgebra ℂ V] [FiniteDimensional ℂ V] [IsKilling ℂ V]
    (a b : LieSubalgebra ℂ V) [a.IsCartanSubalgebra] [b.IsCartanSubalgebra]
    (c : V ≃ₗ⁅ℂ⁆ V) (hm : a.map c.toLieHom = b) :
    ∃ E : a.root ≃ b.root,
      (∀ (alpha : a.root) (H : a),
        (E alpha).1 ((c.ofSubalgebras a b hm) H) = alpha.1 H) ∧
      (∀ (alpha : a.root) (x : V),
        c x ∈ rootSpace b ((E alpha).1 : b → ℂ) ↔
          x ∈ rootSpace a (alpha.1 : a → ℂ)) := by
  obtain ⟨F, _, hspace, _⟩ := exists_rootEquiv_of_complexCartan_map a c
  letI : (a.map c.toLieHom).IsCartanSubalgebra := isCartanSubalgebra_map_lieEquiv a c
  let E : a.root ≃ b.root := F.trans (rootEquivOfCartanEquality hm)
  have hsp (alpha : a.root) (x : V) :
      c x ∈ rootSpace b ((E alpha).1 : b → ℂ) ↔
        x ∈ rootSpace a (alpha.1 : a → ℂ) :=
    (rootSpace_rootEquivOfCartanEquality hm (F alpha) (c x)).symm.trans (hspace alpha x)
  refine ⟨E, ?_, hsp⟩
  intro alpha H
  obtain ⟨v, hv, hvne⟩ := alpha.1.exists_ne_zero
  have hcv : c v ≠ 0 := fun h ↦ hvne (c.injective (h.trans c.map_zero.symm))
  have hleft := IsKilling.lie_eq_smul_of_mem_rootSpace ((hsp alpha v).mpr hv)
    ((c.ofSubalgebras a b hm) H)
  have hright := IsKilling.lie_eq_smul_of_mem_rootSpace hv H
  apply smul_left_injective ℂ hcv
  calc
    (E alpha).1 ((c.ofSubalgebras a b hm) H) • c v =
        ⁅((c.ofSubalgebras a b hm) H).val, c v⁆ := hleft.symm
    _ = ⁅c H.val, c v⁆ := rfl
    _ = c ⁅H.val, v⁆ := (c.map_lie H.val v).symm
    _ = c (alpha.1 H • v) := congrArg c hright
    _ = alpha.1 H • c v := map_smul c _ _


variable {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n)
private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "N" => (originalNativeSymplecticMatrixCoordinates n).lie
local notation "C" => centralCommonCoordinates s hs
local notation "a" => originalNativeFullCartan n
local notation "b" => centralCommonCartan s hs

def centralNativeFullCartanAmbientEquiv : g ≃ₗ⁅ℂ⁆ g := (N).trans (C).symm

/-- The comparison of the two Cartans fixes a native compact grading
whose coordinates change sign under the paired-axis involution. -/
theorem centralNativeFullCartanAmbientEquiv_fix_parameter (l : Fin n → ℝ)
    (hl : ∀ i, l (centralPairedAxes s hs i) = -l i) :
    centralNativeFullCartanAmbientEquiv s hs (originalNativeParameterElement n l) =
      originalNativeParameterElement n l := by
  apply (C).injective
  change C ((C).symm (N (originalNativeParameterElement n l))) =
    C (originalNativeParameterElement n l)
  rw [(C).apply_symm_apply]
  apply Subtype.ext
  rw [centralCommonCoordinates_parameter s hs l hl, originalNativeParameterElement_coordinates]
  change symplecticLeviMatrix (diagonal (fun i ↦ (l i : ℂ))) = _
  rw [symplecticLeviMatrix, diagonal_transpose]

/-- For such a grading the ambient Cartan comparison preserves its
original reductive centralizer. -/
theorem centralNativeFullCartanAmbientEquiv_map_rotationLevi (l : Fin n → ℝ)
    (hl : ∀ i, l (centralPairedAxes s hs i) = -l i) :
    (originalRotationLeviLie n l).map (centralNativeFullCartanAmbientEquiv s hs).toLieHom =
      originalRotationLeviLie n l := by
  let E := centralNativeFullCartanAmbientEquiv s hs
  let H := originalNativeParameterElement n l
  have hH : E H = H := centralNativeFullCartanAmbientEquiv_fix_parameter s hs l hl
  ext X
  constructor
  · rintro ⟨Y, hY, rfl⟩
    apply (originalNativeParameterElement_centralizer n l (E Y)).mp
    have hY' : ⁅H, Y⁆ = 0 := (originalNativeParameterElement_centralizer n l Y).mpr hY
    change ⁅H, E Y⁆ = 0
    calc
      ⁅H, E Y⁆ = ⁅E H, E Y⁆ := congrArg (fun V : g ↦ ⁅V, E Y⁆) hH.symm
      _ = E ⁅H, Y⁆ := (E.map_lie H Y).symm
      _ = 0 := by rw [hY', map_zero]
  · intro hX
    let Y := E.symm X
    have hY : ⁅H, Y⁆ = 0 := by
      apply E.injective
      change E ⁅H, Y⁆ = E (0 : g)
      rw [E.map_lie, hH, show E Y = X from E.apply_symm_apply X, map_zero]
      exact (originalNativeParameterElement_centralizer n l X).mpr hX
    exact ⟨Y, (originalNativeParameterElement_centralizer n l Y).mp hY, E.apply_symm_apply X⟩

theorem centralNativeFullCartan_map :
    (a).map (centralNativeFullCartanAmbientEquiv s hs).toLieHom = (b) :=
  comap_map_coordinates (complexSymplecticDiagonalCartan (Fin n)) (N) (C)

/-- The original and common Cartans have the same ordered diagonal
coordinates under the specified ambient Lie isomorphism. -/
def centralNativeFullCartanEquiv : (a) ≃ₗ⁅ℂ⁆ (b) :=
  (centralNativeFullCartanAmbientEquiv s hs).ofSubalgebras (a) (b)
    (centralNativeFullCartan_map s hs)

theorem centralNativeFullCartanEquiv_coordinates (H : (a)) :
    (C) (centralNativeFullCartanEquiv s hs H).val = (N) H.val := by
  have hv : (centralNativeFullCartanEquiv s hs H).val =
      centralNativeFullCartanAmbientEquiv s hs H.val :=
    LieEquiv.ofSubalgebras_apply _ _ _ _ _
  rw [hv]
  exact (C).apply_symm_apply _

/-- Transport of the actual roots preserves their weights and root
spaces under this same ambient isomorphism. -/
theorem centralCommon_exists_rootEquiv :
    ∃ F : (a).root ≃ (b).root,
      (∀ (alpha : (a).root) (H : (a)),
        (F alpha).1 (centralNativeFullCartanEquiv s hs H) = alpha.1 H) ∧
      (∀ (alpha : (a).root) (x : g),
        centralNativeFullCartanAmbientEquiv s hs x ∈
          rootSpace (b) ((F alpha).1 : (b) → ℂ) ↔
            x ∈ rootSpace (a) (alpha.1 : (a) → ℂ)) :=
  exists_rootEquiv_with_weights (a) (b) (centralNativeFullCartanAmbientEquiv s hs)
    (centralNativeFullCartan_map s hs)

end ClassicalFPP.SectionFour
