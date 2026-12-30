import ClassicalFPP.SectionEightAxisSign
import ClassicalFPP.SectionEightAxisLevi
import AlgebraicFPP.CartanRegularSection

/-! A regular point of the section spanned by the split axes. -/
noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight.StarCoordinates
open SectionSix
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  {P : CartanPair A g} {D : CompactWeightData P} {n r δ : ℕ}
  (C : StarCoordinates D n) (hd : n = 2*r + δ)

local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "J" => Fin n ⊕ Fin n
local notation "A₀" i:arg => C.splitAxis hd i
open ABPTV InnerConjugacy
variable [IsKilling ℂ (ℂ ⊗[ℝ] g)] {z : Fin n → ℝ}
  (T : DiagonalChamber C z) (hδ : δ ≤ 1)
local notation "φ" => C.axisSection hd
local notation "H" => C.splitElement hd
local notation "q" => C.splitParabolic hd

include hδ in
theorem axis_centralizer (Z : 𝔤) (hZ : ⁅H,Z⁆ = 0) :
    ∃ U ∈ P.k, ∃ y, Z = U + (φ) y := by
  have hz : Z ∈ q := by
    apply Submodule.mem_iSup_of_mem ⟨0,le_refl 0⟩
    apply Module.End.mem_eigenspace_iff.mpr
    change ⁅H,Z⁆ = (0:ℂ) • Z
    rw [hZ,zero_smul]
  obtain ⟨U,y,hU,e⟩ := C.centralizer_decomposition hd hδ ⟨Z,hz⟩ hZ
  refine ⟨U.val,hU,y,?_⟩
  have he := congrArg (q).incl e
  rw [map_add] at he
  exact he.trans (congrArg (U.val + ·) (C.axis_sum hd y))

include T hδ in
theorem axis_regular :
    ∀ X ∈ P.p, ∃ y, ∃ D, X = (φ) y + ⁅P.inclusion D,(φ) (fun j ↦ (r:ℂ) - j.val)⁆ := by
  obtain ⟨U,_,_,hU,_⟩ := T.exists_plane_cayley hd hδ
  have hs := adjoint_real_span_of_conjugate T.cartan.h _ U _ hU (T.real_root _)
  have hm : H ∈ P.p := C.axisSection_mem hd (fun j ↦ (r:ℂ) - j.val)
  exact cartan_regular_section P (φ) (C.axisSection_mem hd) (H) hm hs (C.axis_centralizer hd hδ)

end ClassicalFPP.SectionEight.StarCoordinates
