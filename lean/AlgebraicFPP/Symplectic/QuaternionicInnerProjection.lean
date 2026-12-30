import AlgebraicFPP.Symplectic.QuaternionicCoarseData
import AlgebraicFPP.Symplectic.QuaternionicSplitSpan

/-! The relative parabolic in a quaternionic Levi and its projection. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix
open ClassicalFPP.RationalComodule TauCeti.Comodule WithConv
open scoped TensorProduct ComplexConjugate
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1450000
set_option maxRecDepth 4600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive
open CompactMultiplicity

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local irreducible] quaternionicLieCentralizerHopfIdeal

variable (s m : ℕ)
local notation "d" => quaternionicResidualRegularParameters s
local notation "ε" => signaturePlaneSign (Fin (s + m)) (Fin s)
local notation "g₀" => quaternionicSymplecticRealLie ε
local notation "G" => ℂ ⊗[ℝ] g₀
local notation "P" => originalQuaternionicSymplecticCartanPair (s + m) s
local notation "S" => quaternionicResidualSplitElement s m d
local notation "H" => (1 : ℂ) ⊗ₜ[ℝ] S
local notation "q" => quaternionicResidualOrdinaryParabolic s m d
local notation "L" => quaternionicResidualOrdinaryLevi s m d
local notation "M" => quaternionicResidualOrdinaryLeviPair s m d
local notation "A₀" => quaternionicCompactProductCoordinateAlgebra (s + m) s
local notation "A" => ℂ ⊗[ℝ] A₀
local notation "B" => quaternionicResidualOrdinaryCompactCoordinates s m d
local notation "r" => (quaternionicLieCentralizerRestriction (s + m) s H).hom
local notation "σ" => complexificationConjugation g₀
local notation "θ" => complexificationLieEquiv (P).theta
local notation "γ" => CoordinateConjugation.complexification A₀

private local instance : IsKilling ℝ g₀ := quaternionicSymplecticRealLie_isKilling ε
  (signaturePlaneSign_square (Fin (s + m)) (Fin s))
private local instance : IsKilling ℂ G := isKilling_complexification
private local instance : CommRing B := inferInstance
private local instance : Algebra ℂ B := inferInstance
private local instance : Module ℂ B := Algebra.toModule
private local instance : HopfAlgebra ℂ B := inferInstance

local notation "Γ" => (P).pairCoordinatesConjugation
  (originalQuaternionicSymplecticCartanPair_real (s + m) s)


variable (c : Fin s → ℝ) (J : QuaternionicOrdinaryCoarseStage s m c)
local notation "C" => quaternionicResidualOrdinaryLevi s m c
local notation "Kc" => quaternionicResidualOrdinaryLeviPair s m c
local notation "Bc" => quaternionicResidualOrdinaryCompactCoordinates s m c
local notation "p" => J.inner.parabolicData.parabolic
local notation "π" => J.inner.parabolicData.projection
local notation "Γc" => ordinaryLeviPairConjugation s m c
local notation "ΓL" => ordinaryLeviPairConjugation s m d
local notation "R" t:max => quaternionicResidualOrdinarySplitLeviElement s m t
local notation "N" => quaternionicResidualOrdinaryNormalizedData s m d
local notation "χ" => J.zeroCharacter

private local instance : CommRing Bc := inferInstance
private local instance : Algebra ℂ Bc := inferInstance
private local instance : Module ℂ Bc := Algebra.toModule
private local instance : HopfAlgebra ℂ Bc := inferInstance

private theorem compact_of_restriction
    {C₀ D₀ G₀ : Type} [CommRing C₀] [HopfAlgebra ℂ C₀] [CommRing D₀] [HopfAlgebra ℂ D₀]
    [LieRing G₀] [LieAlgebra ℂ G₀] {l₀ : LieSubalgebra ℂ G₀}
    {P₀ : GKCoordinates C₀ G₀} {K₀ : GKCoordinates D₀ G₀}
    (f : GKCoordinates.CompactRestriction P₀ K₀) (L₀ : GKCoordinates D₀ l₀)
    (h : l₀.incl.comp L₀.inclusion = K₀.inclusion)
    {k₀ : LieSubalgebra ℂ G₀} (hk : P₀.inclusion.range = k₀)
    (X : L₀.inclusion.range) : X.val.val ∈ k₀ := by
  rw [← hk]
  obtain ⟨D, hD⟩ := X.property
  exact ⟨f.tangent D, (DFunLike.congr_fun f.inclusion_eq D).symm.trans
    ((DFunLike.congr_fun h D).symm.trans (congrArg Subtype.val hD))⟩

/-- The compact tangent of an ordinary Levi embeds into the ambient
compact Lie algebra. -/
theorem ordinary_compact_mem_k (t : Fin s → ℝ)
    (X : (quaternionicResidualOrdinaryLeviPair s m t).inclusion.range) :
    X.val.val ∈ (P).k :=
  compact_of_restriction (quaternionicLieCentralizerRestrictionPair (s + m) s
    ((1 : ℂ) ⊗ₜ[ℝ] quaternionicResidualSplitElement s m t))
    (quaternionicResidualOrdinaryLeviPair s m t)
    (quaternionicResidualOrdinaryLeviPair_inclusion s m t) (P).range_eq_fixed X

theorem ordinary_split_commute (t : Fin s → ℝ) : (R t).val ∈ C := by
  let E := quaternionicResidualOrdinaryLeviCanonicalEquiv s m d
  have hh : ⁅R c, R t⁆ = 0 := by
    apply E.injective
    change E ⁅R c, R t⁆ = E 0
    rw [E.map_lie, map_zero]
    apply Subtype.ext
    apply Subtype.ext
    change ⁅(E (R c)).val.val, (E (R t)).val.val⁆ = 0
    unfold E
    rw [quaternionicResidualOrdinarySplitLeviElement_coordinates,
      quaternionicResidualOrdinarySplitLeviElement_coordinates]
    simp [Ring.lie_def, Matrix.diagonal_mul_diagonal', mul_comm]
  exact congrArg Subtype.val hh

/-- Containment of the parabolics gives containment of the compact
tangent algebras. Every real split direction belongs to both Levis. -/
theorem regular_levi_in_coarse (X : L) (j : (N).parabolicData.parabolic →ₗ⁅ℂ⁆
    (quaternionicResidualOrdinaryNormalizedData s m c).parabolicData.parabolic)
    (hj : ∀ U, (j U).val = U.val) : X.val ∈ C := by
  refine regular_levi_spanned s m ((C).comap (L).incl).toSubmodule ?_ (ordinary_split_commute s m c) X
  intro D
  let Y := (M).inclusion D
  have hk := ordinary_compact_mem_k s m d ⟨Y, D, rfl⟩
  let U : (N).parabolicData.parabolic := ⟨Y.val, adjointCentralizer_le_nonnegative H Y.property⟩
  have hu : Y.val ∈ quaternionicResidualOrdinaryParabolic s m c := by
    change U.val ∈ quaternionicResidualOrdinaryParabolic s m c
    rw [← hj U]
    exact (j U).property
  exact (quaternionicResidualOrdinaryParabolic_compact_iff s m c _ hk).mp hu

theorem inner_parabolic_mem (U : C) : U ∈ p ↔ U.val ∈ q := by
  rw [J.inner_parabolic]
  rfl

theorem inner_parabolic_conjugate (U : C) (hU : U ∈ p) : (Γc).lie U ∈ p :=
  (inner_parabolic_mem s m c J _).mpr
    (ordinaryParabolic_conjugate s m d U.val ((inner_parabolic_mem s m c J _).mp hU))

/-- Relative Levi projection is onto the entire regular Levi. -/
theorem inner_projection_surjective : Function.Surjective (π) := by
  intro X
  let Y : C := ⟨X.val, regular_levi_in_coarse s m c X J.fineInclusion J.fineInclusion_val⟩
  let U : p := ⟨Y, (inner_parabolic_mem s m c J Y).mpr
    (adjointCentralizer_le_nonnegative H X.property)⟩
  exact ⟨U, Subtype.ext ((J.inner_projection U).trans
    (congrArg Subtype.val (quaternionicResidualOrdinaryLeviProjection_left s m d X)))⟩

theorem inner_projection_conjugate (U V : p) (h : (Γc).lie U.val = V.val) :
    (ΓL).lie (π U) = π V := by
  let f (Y : p) : q := ⟨Y.val.val, (inner_parabolic_mem s m c J _).mp Y.property⟩
  have hf (Y : p) : π Y = quaternionicResidualOrdinaryLeviProjection s m d (f Y) :=
    Subtype.ext (J.inner_projection Y)
  rw [hf, hf]
  exact ordinaryProjection_conjugate s m d (f U) (f V) (congrArg Subtype.val h)

/-- The ambient Killing form supplies trace coordinates on the
relative ordinary parabolic. -/
theorem inner_traceCoordinates
    (hspan : (p).toSubmodule ⊔ (Kc).inclusion.range.toSubmodule = ⊤) :
    Nonempty (TraceCoordinates (Kc) (p)) := by
  apply traceCoordinates_of_cartan (P) (Kc) (p) hspan (ordinaryLevi_trace_ad s m c)
    (C).incl Subtype.val_injective (ordinary_compact_mem_k s m c)
  intro X
  have hc : (Γc).lie X.val ∈ (Kc).inclusion.range := by
    obtain ⟨D, hD⟩ := X.property
    exact ⟨(Γc).coordinate.tangent D, ((Γc).inclusion D).symm.trans (congrArg (Γc).lie hD)⟩
  exact ⟨⟨_, hc⟩, rfl, inner_parabolic_conjugate s m c J X.val⟩

end ClassicalFPP.SectionFive
