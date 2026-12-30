import AlgebraicFPP.UnitaryOrientedSplit
import AlgebraicFPP.UnitaryPrincipalAngular
import AlgebraicFPP.UnitaryPrincipalEigenMultiplicity
import AlgebraicFPP.Symplectic.BlockEvaluation

/-! The common evaluation on the angular lines of a principal series. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv Matrix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 790000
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
variable {V : Type} [AddCommGroup V] [Module ℂ V]

/-- A simultaneous compact eigenvector, with the offsets of the
specified block orientations. -/
def AngularVector (b : Fin d.length → Bool)
    (ρ : Q.levi →ₗ⁅ℂ⁆ Module.End ℂ V) (v : V) : Prop :=
  ∀ x : Q.levi, (∃ L, Q.leviPair.inclusion L = x) →
    ρ x v = (d.orient b).angularTrace 0 (C.lie x.val) • v

theorem angular_vector_iff (b : Fin d.length → Bool)
    (ρ : Q.levi →ₗ⁅ℂ⁆ Module.End ℂ V) :
    (Q.withOrientations b).HasAngularLine 0 ρ ↔ ∃ v, v ≠ 0 ∧ Q.AngularVector b ρ v := by
  constructor
  · rintro ⟨v,hv,he⟩
    refine ⟨v,hv,fun x hx ↦ ?_⟩
    obtain ⟨A',B',h⟩ := (UnitarySection.compact_iff _).mp ((Q.compact_levi x).mp hx)
    exact he x A' B' h
  rintro ⟨v,hv,he⟩
  exact ⟨v,hv,fun x A' B' h ↦ he x
    ((Q.compact_levi x).mpr ((UnitarySection.compact_iff _).mpr ⟨A',B',h⟩))⟩

/-- The differential of the inducing character is tested on the
specified split Borel. -/
def BorelEvaluation (ρ : Q.levi →ₗ⁅ℂ⁆ Module.End ℂ V) (f : V →ₗ[ℂ] ℂ) : Prop :=
  ∀ (x : Q.levi) (b : Q.borel), x.val = b.val → ∀ v,
    f (ρ x v) = Q.inducingDifferential b * f v

/-- One evaluation works for all orientations of the same principal
series and does not vanish on any of the nonzero angular lines. -/
theorem principal_angular_evaluation (Z : Representations.{0} Q.leviPair)
    (hZ : Q.IsPrincipalSeries Z) :
    ∃ f : Z.V →ₗ[ℂ] ℂ, Q.BorelEvaluation Z.action f ∧
      (∀ v, (∀ k', f (Z.compactAction k' v) = 0) → v = 0) ∧
      ∀ b, (d.orient b).IsValid → ∀ v, v ≠ 0 → Q.AngularVector b Z.action v → f v ≠ 0 := by
  obtain ⟨W,Y,e,hW,hY,h⟩ := hZ
  obtain ⟨a,ha,hs⟩ := separating_induced_evaluation Q.splitCompactRestriction
    (LieSubalgebra.inclusion Q.borel_le) Q.borel_compact_span hY (Z := Z) (e := e) h
  obtain ⟨t⟩ := Module.nonempty_linearEquiv_of_finrank_eq_one hW.1
  let f := t.symm.toLinearMap.comp a
  have hf (v) (hv : ∀ l, f (Z.compactAction l v) = 0) : v = 0 :=
    hs v fun l ↦ t.symm.injective ((hv l).trans (map_zero _).symm)
  refine ⟨f,?_,hf,?_⟩
  · intro x b hx v
    have he : x = LieSubalgebra.inclusion Q.borel_le b := Subtype.ext hx
    rw [he]
    change t.symm (a _) = _ * t.symm (a v)
    rw [ha,hW.2.1,map_smul,smul_eq_mul]
    rfl
  intro b hb v hv he hz
  obtain ⟨η,hη⟩ := (Q.withOrientations b).angular_character hb
  have h' := eigenvector_of_compact_differential (Z := Z) Q.connected η v (by
    intro T
    rw [he _ ⟨T,rfl⟩,hη]
    rfl)
  apply hv (hf v ?_)
  intro l
  rw [h',map_smul,hz,smul_zero]

variable {b b' : Fin d.length → Bool} {Z : Representations.{0} Q.leviPair}

theorem opposite_parallelogram_offsets
    (hk : (d.block k).IsParallelogram) (h : b k ≠ b' k) :
    ∃ s : ℂ, s*s = 1 ∧ (((d.orient b).block k).orientationOffset : ℂ) * s = 1/2 ∧
      (((d.orient b').block k).orientationOffset : ℂ) * s = -(1/2) := by
  unfold UnitaryBlock.orientationOffset
  dsimp only [UnitaryBlockDatum.orient,UnitaryBlock.reversed]
  rcases hk with e|e <;> cases hb : b k <;> cases hb' : b' k <;>
    first
    | exact (h (hb.trans hb'.symm)).elim
    | refine ⟨1,?_⟩ <;> norm_num [UnitaryBlockDatum.orient,hb,hb',
        UnitaryBlock.orientationOffset,UnitaryBlock.reversed,e] <;> done
    | refine ⟨-1,?_⟩ <;> norm_num [UnitaryBlockDatum.orient,hb,hb',
        UnitaryBlock.orientationOffset,UnitaryBlock.reversed,e]

/-- Every angular line of a prescribed orientation has multiplicity
one in the full principal series. -/
theorem angular_proportional (hb : (d.orient b).IsValid) (hZ : Q.IsPrincipalSeries Z)
    {v w : Z.V} (hn : v ≠ 0) (hv : Q.AngularVector b Z.action v)
    (hw : Q.AngularVector b Z.action w) : ∃ c : ℂ, w = c • v := by
  exact (Q.withOrientations b).principal_eigen_proportional hb
    (Q.principal_withOrientations b Z hZ) v w hn hv hw

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
