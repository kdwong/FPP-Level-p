import AlgebraicFPP.Symplectic.SplitLevis
import AlgebraicFPP.HCForms
import ClassicalFPP.SectionFourTrivialWallBranching
import ClassicalFPP.SectionFourTrivialWallFineWitness
import ClassicalFPP.SectionFourTrivialWallWeylWeights
import ClassicalFPP.SectionFourTrivialWallRowBounds
import Mathlib.Data.Finset.Sort

noncomputable section
open Langlands.HarishChandra

set_option quotPrecheck false

open Matrix LieAlgebra LieModule TauCeti.Comodule WithConv
open Langlands.RealCoveringGroups ClassicalFPP.RationalComodule

open scoped TensorProduct

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option maxRecDepth 3200
set_option cleanup.letToHave false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing
attribute [local instance] lemma47_matrixDiagonal_nilpotent

variable {r m R j b : ℕ}
local notation "I" => Fin (r + 1)
local notation "J₀" => Lemma47SplitBlock R j b
local notation "I₀" => @lemma47SplitBlockAxes R j b
local notation "C" => compactSymplecticCoordinateAlgebra (r + 1)
local notation "Vec" τ => (Fin (τ).dim → ℂ)
local notation "H" => matrixDiagonalLie (r + 1)
local notation "Q" ξ => (matrixRowWeight (r + 1) (fun i ↦ ((ξ i : ℤ) : ℂ)) : H → ℂ)

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (τ : CompactType C) : LieRingModule (Matrix I I ℂ) (Vec τ) :=
  LieRingModule.compLieHom (Vec τ) (originalCompactMatrixAction (r + 1) τ.action)
private local instance (τ : CompactType C) : LieModule ℂ (Matrix I I ℂ) (Vec τ) :=
  LieModule.compLieHom (Vec τ) (originalCompactMatrixAction (r + 1) τ.action)

variable (e : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R j b) ≃ Fin (r + 1))
local notation "fine" => (lemma47ProductBlockLabel (n := r) e)
local notation "ord" => lemma47WallOrder e
local notation:max "splitGrade" d:arg => @lemma47SplitAxis (r + 1) (Fin m) J₀ I₀ e d
local notation:max "splitCoord" d:arg => (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate (splitGrade d))
local notation "framePoint" => lemma47NativePointOfMatrix (r + 1) (lemma47CompactIsotropicFrame e)

private theorem exists_fintype_equiv_injectiveOrder
    {U : Type*} [Fintype U] (key : U → ℕ) (hkey : Function.Injective key)
    (s : ℕ) (hs : Fintype.card U = s) :
    ∃ f : Fin s ≃ U, StrictMono (fun i ↦ key (f i)) := by
  let _ : LinearOrder U := LinearOrder.lift' key hkey
  let f := Fintype.orderIsoFinOfCardEq U hs
  refine ⟨f.toEquiv, fun i j hij ↦ ?_⟩
  change f i < f j
  exact f.strictMono hij

/-- The actual active block of a coarsened compact constituent is
numbered by its wall order. The weight bounds on the original
coordinates restrict to the ordered local row. -/
theorem lemma47_wall_ordered_weight
    {G : Type} [Fintype G] [DecidableEq G]
    (label : Option J₀ → G) (a : G) (s : ℕ)
    (hs : Fintype.card {i : I // (label ∘ fine) i = a} = s)
    (τ : CompactType C)
    (U : Subrepresentation (matrixBlockPointRepresentation (label ∘ fine) τ.action)) (hU : IsAtom U)
    (ξ : I → ℤ) (u : U.toSubmodule) (hu : (u : Vec τ) ≠ 0)
    (hξ : (u : Vec τ) ∈ weightSpace (Vec τ) (Q ξ))
    (hupper : ∀ i j, (label ∘ fine) i = (label ∘ fine) j → ord i < ord j →
      (originalCompactMatrixAction (r + 1) τ.action) (Matrix.single i j (1 : ℂ)) u = 0)
    (A ε trace : ℤ)
    (htrace : (∑ i, if (label ∘ fine) i = a then ξ i else 0) = trace + 2 * ε)
    (hcap : ∀ i, (label ∘ fine) i = a → ξ i ≤ A + ε)
    (hpair : ∀ i j, i ≠ j → (label ∘ fine) i = a → (label ∘ fine) j = a →
      ξ i + ξ j ≤ 2 * A + ε) :
    ∃ f : Fin s ≃ {i : I // (label ∘ fine) i = a},
      StrictMono (fun i ↦ ord (f i).val) ∧
      TrivialLineWallRowBounds A ε trace (fun i ↦ ξ (f i).val) := by
  classical
  let I_a := {i : I // (label ∘ fine) i = a}
  obtain ⟨f, horder⟩ := exists_fintype_equiv_injectiveOrder (fun i : I_a ↦ ord i.val)
    ((lemma47WallOrder_injective e).comp Subtype.val_injective) s hs
  refine ⟨f, horder, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro i j hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact matrixBlockPointSubrepresentation_highest_dominant τ (label ∘ fine) ord
        (fun _ _ _ h ↦ lemma47WallOrder_injective e h)
        U hU ξ u u.property hu hξ hupper (f i).val (f j).val
        ((f i).property.trans (f j).property.symm) (horder hlt)
  · have hsum : (∑ i : Fin s, ξ (f i).val) = ∑ i : I_a, ξ i.val :=
      f.sum_comp (fun i : I_a ↦ ξ i.val)
    have hfilter : (∑ i : I_a, ξ i.val) = ∑ i, if (label ∘ fine) i = a then ξ i else 0 := by
      rw [← Finset.sum_subtype (Finset.univ.filter (fun i : I ↦ (label ∘ fine) i = a))
        (fun i ↦ by simp) ξ, Finset.sum_filter]
    exact hsum.trans (hfilter.trans htrace)
  · exact fun i ↦ hcap _ (f i).property
  · intro i j hij
    exact hpair _ _ (fun h ↦ hij (f.injective (Subtype.ext h))) (f i).property (f j).property

/-- The active exchange block has precisely the axes of its two
inducing blocks. -/
theorem lemma47_wall_exchange_card
    (e : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R j b) ≃ Fin (r + 1))
    (p q : Lemma47SplitBlock R j b) (hpq : p ≠ q) :
    Fintype.card {i : Fin (r + 1) //
      (lemma47ProductBlockLabel e i).bind (splitExchangeWallLabels p q hpq) =
      some (⟨p, hpq⟩ : {j : J₀ // j ≠ q})} =
      Fintype.card (I₀ p) + Fintype.card (I₀ q) := by
  classical
  let label := splitExchangeWallLabels p q hpq
  let a : {j : J₀ // j ≠ q} := ⟨p, hpq⟩
  let f : splitCoarseBlock I₀ label a ≃ {i : Fin (r + 1) //
      (lemma47ProductBlockLabel e i).bind label = some a} :=
    lemma47WallPositiveAxisEquiv e label a
  let g := splitExchangeWallActiveBlockEquiv I₀ p q hpq
  rw [← Fintype.card_congr f, Fintype.card_congr g, Fintype.card_sum]

/-- The active end block consists of the original residual axes and the
axis of the vanishing line. -/
theorem lemma47_wall_end_card
    (e : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R j b) ≃ Fin (r + 1))
    (p : Lemma47SplitBlock R j b) :
    Fintype.card {i : Fin (r + 1) //
      (lemma47ProductBlockLabel e i).bind (splitEndWallLabels p) =
      (none : Option {j : J₀ // j ≠ p})} =
      m + Fintype.card (I₀ p) := by
  classical
  let label := splitEndWallLabels p
  let f : splitCoarseResidual (Z := Fin m) I₀ label ≃ {i : Fin (r + 1) //
      (lemma47ProductBlockLabel e i).bind label = none} :=
    lemma47WallResidualAxisEquiv e label
  let g := splitEndWallResidualEquiv (Z := Fin m) I₀ p
  rw [← Fintype.card_congr f, Fintype.card_congr g, Fintype.card_sum, Fintype.card_fin]

/-- The ordered local row of a contributing wall atom is derived from
the inducing coefficient of the actual enlarged standard module. -/
theorem lemma47_wall_row_of_contributing_atom
    (d : J₀ → ℝ) (hd : ∀ p, 0 < d p) (he : Function.Injective d)
    {G : Type} [Fintype G] [DecidableEq G]
    (label : Option J₀ → G) (a : G)
    (hl : ∀ {x y}, label x ≠ a → label x = label y → x = y)
    (s : ℕ) (hsize : Fintype.card {i : I // (label ∘ fine) i = a} = s)
    (A : ℕ) (hA : 0 < A) (k : Fin R → ℕ) (hk : ∀ i, 0 < k i)
    (trace : ℤ)
    (hbase : (∑ i, if (label ∘ fine) i = a then
      (EnlargedCompactWeight.original (A : ℤ) k).row
        ((lemma47ProductAxes.trans e).symm i) else 0) = trace)
    (Y : HC.{0} (splitSymplecticPresentation m).pair) (hY : (ABPTV.inCoordinates (splitSymplecticPresentation m) Y).IsIrreducible)
    (u₀ : Y.obj.V) (hu₀ : u₀ ≠ 0)
    (hscalar : ∀ X : Matrix (Fin m) (Fin m) ℂ,
      originalCompactMatrixAction m (ABPTV.inCoordinates (splitSymplecticPresentation m) Y).coaction X u₀ = ((A : ℂ) * X.trace) • u₀)
    (hlower : ∀ X : symmetricMatrices (Fin m), Y.obj.lieAction
      ((originalNativeSymplecticMatrixCoordinates m).lie.symm (symplecticLower X)) u₀ = 0)
    (δ τ : CompactType C) (μ ν : I → ℤ) (e₀ : EnlargedCompactWeight.Coordinates R j b m ≃ I)
    (hμ : ∀ i, μ i = (EnlargedCompactWeight.original (A : ℤ) k).row (e₀.symm i))
    (hμdom : Antitone μ) (hνdom : Antitone ν) (hcap : ∀ i, ν i ≤ (A : ℤ) + 1)
    (hδ : (originalNativeCompactWeightData (r + 1)).IsHighestWeight δ
      (originalNativeCompactWeight (r + 1) (fun i ↦ (μ i : ℂ))))
    (hτ : (originalNativeCompactWeightData (r + 1)).IsHighestWeight τ
      (originalNativeCompactWeight (r + 1) (fun i ↦ (ν i : ℂ))))
    (hocc : τ.Occurs (compactPieriTensorCoaction δ (lemma47SymmetricSquare (r + 1))))
    (U : Subrepresentation (matrixBlockPointRepresentation (label ∘ fine) τ.action)) (hU : IsAtom U) :
    let Z := lemma47SplitInducingCoefficient (n := r + 1) (m := m)
      (R := R) (j := j) (b := b) e d hd he A k hk (ABPTV.inCoordinates (splitSymplecticPresentation m) Y)
    ∀ (F : (Vec τ) →ₗ[ℂ] Z.V),
      (∃ v ∈ U.toSubmodule, F (atPoint (framePoint).ofConv τ.action v) ≠ 0) →
      (∀ (p : splitCoord d →ₐ[ℂ] ℂ) (v : Vec τ),
        F (atPoint (p.comp (lemma47SplitCompactComplexRestriction (n := r + 1) (splitGrade d)).toAlgHom) τ.action v) =
          atPoint p Z.coaction (F v)) →
      ∃ (f : Fin s ≃ {i : I // (label ∘ fine) i = a}) (ξ : I → ℤ) (u : U.toSubmodule)
        (ε : ℤ), (u : Vec τ) ≠ 0 ∧ (u : Vec τ) ∈ weightSpace (Vec τ) (Q ξ) ∧
        (∀ i j, (label ∘ fine) i = (label ∘ fine) j → ord i < ord j →
          (originalCompactMatrixAction (r + 1) τ.action) (Matrix.single i j (1 : ℂ)) u = 0) ∧
        (ε = 0 ∨ ε = 1) ∧ StrictMono (fun i ↦ ord (f i).val) ∧
        TrivialLineWallRowBounds A ε trace (fun i ↦ ξ (f i).val) ∧
        ∃ (κ : I → ℤ) (z : U.toSubmodule), (z : Vec τ) ≠ 0 ∧
          (z : Vec τ) ∈ weightSpace (Vec τ) (Q κ) ∧
          (lemma47ProductWeight e κ).RaisedOnce (A : ℤ) k := by
  intro Z F hF hcov
  obtain ⟨ξ, u, hu, hξ, hupper, ε, hε, htrace, hentries, hpairs, hfine⟩ :=
    lemma47_wall_highest_and_fine_weight_bounds e d hd he label a hl A hA k hk Y hY u₀ hu₀ hscalar hlower
      δ τ μ ν e₀ hμ hμdom hνdom hcap hδ hτ hocc U hU F hF hcov
  rw [hbase] at htrace
  obtain ⟨f, horder, hrow⟩ := lemma47_wall_ordered_weight e label a s hsize τ U hU
    ξ u hu hξ hupper A ε trace htrace hentries hpairs
  exact ⟨f, ξ, u, ε, hu, hξ, hupper, hε, horder, hrow, hfine⟩

/-- On the actual merged plane-line factor the spread of the ordered
wall row is either the original plane degree or that degree plus one.
The lower bound uses the fine constituent in the same coarse atom. -/
theorem lemma47_planeLine_wall_spread
    (p : Fin R) (q : Fin b) (A ε : ℤ) (k : Fin R → ℕ)
    (τ : CompactType C) :
    let p₀ : J₀ := .inl p
    let q₀ : J₀ := .inr (.inr q)
    let hpq : p₀ ≠ q₀ := Sum.inl_ne_inr
    let a := some (⟨p₀, hpq⟩ : {j : J₀ // j ≠ q₀})
    let L : I → Option {i : J₀ // i ≠ q₀} := fun x ↦
      (fine x).bind (splitExchangeWallLabels p₀ q₀ hpq)
    ∀ (U : Subrepresentation (matrixBlockPointRepresentation L τ.action)) (hU : IsAtom U)
      (f : Fin 3 ≃ {x : I // L x = a}) (ξ : I → ℤ) (u : U.toSubmodule),
      (u : Vec τ) ≠ 0 →
      (u : Vec τ) ∈ weightSpace (Vec τ) (Q ξ) →
      (∀ i j, L i = L j → ord i < ord j →
        (originalCompactMatrixAction (r + 1) τ.action) (Matrix.single i j (1 : ℂ)) u = 0) →
      StrictMono (fun i ↦ ord (f i).val) →
      TrivialLineWallRowBounds A ε (3 * A - k p - 1) (fun i ↦ ξ (f i).val) →
      ∀ (κ : I → ℤ) (z : U.toSubmodule), (z : Vec τ) ≠ 0 →
        (z : Vec τ) ∈ weightSpace (Vec τ) (Q κ) →
        (lemma47ProductWeight e κ).RaisedOnce A k →
        ξ (f 0).val - ξ (f 2).val = k p ∨ ξ (f 0).val - ξ (f 2).val = k p + 1 := by
  intro p₀ q₀ hpq a L U hU f ξ u hu hξ hupper horder hrow κ z hz hzκ hraise
  let i₀ := e (.inr ⟨p₀, 0⟩)
  let i₁ := e (.inr ⟨p₀, 1⟩)
  have hi₀ : L i₀ = a := by
    change (lemma47ProductBlockLabel e (e (.inr ⟨p₀, (0 : Fin 2)⟩))).bind
      (splitExchangeWallLabels p₀ q₀ hpq) = a
    simp only [lemma47ProductBlockLabel, Equiv.symm_apply_apply]
    exact (splitExchangeWallLabels_eq_active p₀ q₀ hpq p₀).mpr (Or.inl rfl)
  have hi₁ : L i₁ = a := by
    change (lemma47ProductBlockLabel e (e (.inr ⟨p₀, (1 : Fin 2)⟩))).bind
      (splitExchangeWallLabels p₀ q₀ hpq) = a
    simp only [lemma47ProductBlockLabel, Equiv.symm_apply_apply]
    exact (splitExchangeWallLabels_eq_active p₀ q₀ hpq p₀).mpr (Or.inl rfl)
  have hi01 : i₀ ≠ i₁ := fun h ↦ by
    have h' := Sum.inr.inj (e.injective h)
    exact (by decide : (0 : Fin 2) ≠ 1) (eq_of_heq (Sigma.mk.inj_iff.mp h').2)
  have hf02 : (f 0).val ≠ (f 2).val := fun h ↦
    (by decide : (0 : Fin 3) ≠ 2) (f.injective (Subtype.ext h))
  have hfirst (x : I) (hx : L x = L (f 0).val) : ord (f 0).val ≤ ord x := by
    obtain ⟨j, hj⟩ := f.surjective ⟨x, hx.trans (f 0).property⟩
    rw [← show (f j).val = x from congrArg Subtype.val hj]
    exact horder.monotone (Fin.zero_le _)
  have hlast (x : I) (hx : L x = L (f 2).val) : ord x ≤ ord (f 2).val := by
    obtain ⟨j, hj⟩ := f.surjective ⟨x, hx.trans (f 2).property⟩
    rw [← show (f j).val = x from congrArg Subtype.val hj]
    exact horder.monotone (Fin.le_last _)
  have hdiff : κ i₀ - κ i₁ = k p := hraise.plane_spread p
  have hbound := matrixBlockPointSubrepresentation_abs_sub_le_spread τ L ord
    (fun _ _ _ h ↦ lemma47WallOrder_injective e h) U hU ξ u u.property hu hξ hupper
    κ z z.property hz hzκ (f 0).val (f 2).val i₀ i₁
    ((f 0).property.trans (f 2).property.symm)
    (hi₀.trans (f 0).property.symm) (hi₁.trans (f 0).property.symm)
    hf02 hi01 hfirst hlast
  apply hrow.planeLine
  rwa [hdiff, abs_of_nonneg (Int.natCast_nonneg _)] at hbound

end ClassicalFPP.SectionFour
