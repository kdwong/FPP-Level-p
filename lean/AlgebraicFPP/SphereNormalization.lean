import SharedGK.Modules.Basic
import AlgebraicFPP.SphereExchange
import AlgebraicFPP.SphereRadicalTrace
import AlgebraicFPP.SphereClifford

/-! Normalization and exchange for a full orthogonal frame. -/

noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule ClassicalFPP.SectionSeven
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxRecDepth 4600
set_option maxHeartbeats 845000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryInduction.NormalizedData
open Angular



attribute [local instance 100] LieRing.ofAssociativeRing
open ClassicalFPP.SectionFour

variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] {P : CartanPair A₀ g₀} [ρP : P.pairCoordinates.Presentation]
  [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)]

local notation "g" => ℂ ⊗[ℝ] g₀
local notation "θ" => complexificationLieEquiv P.theta

variable {B l : Type} [CommRing B] [HopfAlgebra ℂ B] [LieRing l] [LieAlgebra ℂ l]
  {L : GKCoordinates B l} [L.Presentation]
  (N : NormalizedData P.pairCoordinates L)
  (Z : Representations.{0} L)

local notation "q" => N.parabolicData.parabolic

local notation "u" => N.parabolicData.compact.coordinate.toAlgHom

open Sphere Module ABPTV

variable {a ι : Type} [AddCommGroup a] [Module ℂ a] [Fintype ι]
    (D : SplitData N a)

local notation "G" μ:max => N.operatorGraph (D.character μ) Z


/-- The half-density shift is determined by the trace on the radical.
The split axis itself can belong to the radical or to the Levi. -/
theorem halfDensity_sphere (F : OrthogonalFrame ι (g)) (hf : F.Full)
    (hl : LinearIndependent ℂ (fun i : ι ↦ F.positive i))
    (hq : (q) = nonnegativeAdjointSubalgebra (F.X none))
    (H : q) (hH : H.val = F.X none)
    (hp : ∀ V : q, ⁅H,V⁆ = V → N.parabolicData.projection V = 0) :
    N.halfDensity.differential H = (Fintype.card ι : ℂ)/2 := by
  have hm (i : ι) : F.positive i ∈ LinearMap.range N.parabolicData.radicalEmbedding := by
    rw [N.parabolicData.radical_range]
    let V : q := ⟨F.positive i, by rw [hq]; exact F.positive_mem hf i⟩
    have he : ⁅H,V⁆ = V := by
      apply Subtype.ext
      change ⁅H.val, F.positive i⁆ = F.positive i
      rw [hH,F.axial_positive hf]
    exact ⟨V,hp V he,rfl⟩
  have he (v : N.parabolicData.radical.V) :
      N.parabolicData.radicalEmbedding v ∈ nonnegativeAdjointSubalgebra (F.X none) := by
    have hv := LinearMap.mem_range_self N.parabolicData.radicalEmbedding v
    rw [N.parabolicData.radical_range] at hv
    obtain ⟨V,_,hv⟩ := hv
    rw [← hv,← hq]
    exact V.property
  have ht := F.trace_axial hf hl N.parabolicData.radicalEmbedding
    N.parabolicData.radical_injective (N.parabolicData.radical.action H)
    (fun v ↦ by rw [N.parabolicData.radical_action,hH]) hm he
  rw [N.halfTrace,ht]
  ring

/-- For a full frame the bracket identities give both the generators
of the ordinary parabolic and the shift. The two possible quadratic
actions are supplied by the trivial and Clifford fibre theorems. -/
theorem regular_exchange_of_full_frame
    (F : OrthogonalFrame ι (g)) (R : ι → ι → End ℂ Z.V)
    (K : CompactRealization A₀) (hP : P.AdjointDefinedOverReal)
    (hB : AlgebraicPointsSeparate B)
    (h : CartanEquivariant P) (Y : g₀) (hy : P.theta Y = -Y)
    (hq : (q) = nonnegativeAdjointSubalgebra ((1 : ℂ) ⊗ₜ[ℝ] Y))
    (hf : F.Full) (H : q) (hH : H.val = F.X none) (hY : (1 : ℂ) ⊗ₜ[ℝ] Y = F.X none)
    (hh : Z.action (N.parabolicData.projection H) = 0) (hz : D.projection H ≠ 0)
    (hp : ∀ V : q, ⁅H,V⁆ = V → N.parabolicData.projection V = 0)
    (hinter : ∀ V : q, V.val ∈ P.k → V ∈ N.parabolicData.parabolicPair.inclusion.range)
    (hm : ∀ (i j : ι) (V : q), V.val = F.J (some i) (some j) →
      Z.action (N.parabolicData.projection V) = R i j)
    (hc : ∀ (i j : Option ι), F.J i j ∈ P.k)
    (hr : ∀ (i j : Option ι), complexificationConjugation g₀ (F.J i j) = F.J i j)
    (hk : PreservesRotations (ι := ι) P.pairCoordinates (u) F)
    (c : ℂ) (hb : PlaneActions.FibreRelations R c) :
    N.HasRegularExchange Z D h Y hy hq := by
  have hq' : (q) = nonnegativeAdjointSubalgebra (F.X none) := by rw [hq,hY]
  have hx : (θ) (F.X none) = - F.X none := by
    rw [← hY]
    exact P.cartan_split_neg Y hy
  have hj (i j : Option ι) : (θ) (F.J i j) = F.J i j :=
    (SectionSix.cartan_compact_iff_complexTheta_fixed P _).mp (hc i j)
  have hl := F.positive_independent hf (θ).toLinearMap (negative_boosts (P := P) F hx hc) hj
  have hd := N.halfDensity_sphere F hf hl hq' H hH hp
  refine N.regular_exchange_of_sphere Z D F R K hP hB h Y hy hq H hH hY hh hd hz
    ?_ ?_ ?_ hc hr hk c hb
  · intro i
    let V : q := ⟨F.positive i, by rw [hq']; exact F.positive_mem hf i⟩
    refine ⟨V,rfl,Subtype.ext ?_⟩
    change ⁅H.val,F.positive i⁆ = F.positive i
    rw [hH,F.axial_positive hf]
  · intro i j
    let V : q := ⟨F.J (some i) (some j),by rw [hq']; exact F.transverse_mem i j⟩
    exact ⟨V,rfl,hinter V (hc _ _),hm i j V rfl⟩
  · intro V
    apply F.nonnegative_le_span hf
    rw [← hq']
    exact V.property

end ClassicalFPP.OrdinaryInduction.NormalizedData
