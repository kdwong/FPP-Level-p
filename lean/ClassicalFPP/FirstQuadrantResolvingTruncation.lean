import ClassicalFPP.FirstQuadrantPairTotal
import ClassicalFPP.ResolvingTruncation

noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace ClassicalFPP

local notation "s" => ComplexShape.up ℕ

namespace Representations

universe u

variable {B g : Type*} [CommRing B] [Bialgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates B g} [P.Presentation]

set_option hygiene false in
local notation "C" => Representations.{u} P

attribute [local instance] hasTotal_natCochain

private def scaleIsoByUnit {X Y : C} (e : X ≅ Y) (r : ℤˣ) : X ≅ Y where
  hom := r • e.hom
  inv := r⁻¹ • e.inv
  hom_inv_id := by
    rw [Linear.units_smul_comp, Linear.comp_units_smul, smul_smul, mul_inv_cancel, one_smul,
      Iso.hom_inv_id]
  inv_hom_id := by
    rw [Linear.units_smul_comp, Linear.comp_units_smul, smul_smul, inv_mul_cancel, one_smul,
      Iso.inv_hom_id]

variable (K : HomologicalComplex₂ C (s) (s)) (p : ℕ)
  (h : ∀ i j, i ≠ p → IsZero ((K.X i).X j))

local notation "e" => finalCochainEmbedding p
local notation "A" => (K.X p).extend (e)
local notation "T" => K.total (s)
local notation "r" => (s).ε p

private def totalColumnTermIso (i : ℕ) : (A).X i ≅ (T).X i := by
  classical
  by_cases hi : ∃ j, p + j = i
  · have he : (e).f hi.choose = i := hi.choose_spec
    exact (K.X p).extendXIso (e) he ≪≫
      scaleIsoByUnit
        (totalSummandIso_of_singleColumn K p hi.choose h ≪≫ (T).XIsoOfEq hi.choose_spec)
        ((r) ^ hi.choose)
  · have he (j : ℕ) : (e).f j ≠ i := fun hj ↦ hi ⟨j, hj⟩
    have hlt : i < p := by
      apply lt_of_not_ge
      intro hpi
      obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hpi
      exact hi ⟨j, hj.symm⟩
    exact ((K.X p).isZero_extend_X (e) i he).isoZero ≪≫
      (isZero_total_below_singleColumn K hlt h).isoZero.symm

private theorem totalColumnTermIso_hom (i q : ℕ) (hi : p + q = i) :
    (totalColumnTermIso K p h i).hom =
      ((K.X p).extendXIso (e) (i := q) (i' := i) hi).hom ≫
        ((r) ^ q • ((totalSummandIso_of_singleColumn K p q h) ≪≫ (T).XIsoOfEq hi).hom) := by
  classical
  unfold totalColumnTermIso
  dsimp only
  split
  · rename_i hd
    have hq : hd.choose = q := Nat.add_left_cancel (hd.choose_spec.trans hi.symm)
    subst q
    rfl
  · rename_i hn
    exact (hn ⟨q, hi⟩).elim

private theorem totalColumnTermIso_at (q : ℕ) :
    (totalColumnTermIso K p h (p + q)).hom =
      ((K.X p).extendXIso (e) (i := q) (i' := p + q) rfl).hom ≫
        ((r) ^ q • (totalSummandIso_of_singleColumn K p q h).hom) := by
  rw [totalColumnTermIso_hom K p h (p + q) q rfl]
  simp only [HomologicalComplex.XIsoOfEq_rfl, Iso.trans_refl]

/-- The total complex of one nonzero column is the shifted column. The
powers of its horizontal sign remove the sign on its vertical differential. -/
def totalIso_singleColumn : (A) ≅ (T) := by
  refine HomologicalComplex.Hom.isoOfComponents (totalColumnTermIso K p h) ?_
  intro i j hij
  change i + 1 = j at hij
  subst j
  by_cases hi : p ≤ i
  · obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hi
    have he : p + q + 1 = p + (q + 1) := (Nat.add_assoc _ _ _)
    have h₁ : (e).f q = p + q := rfl
    have h₂ : (e).f (q + 1) = p + (q + 1) := rfl
    rw [totalColumnTermIso_at, he, totalColumnTermIso_at,
      (K.X p).extend_d_eq (e) h₁ h₂]
    rw [Category.assoc, Linear.units_smul_comp]
    have hstep :
        (totalSummandIso_of_singleColumn K p q h).hom ≫ (T).d (p + q) (p + (q + 1)) =
        (r) • ((K.X p).d q (q + 1) ≫ (totalSummandIso_of_singleColumn K p (q + 1) h).hom) := by
      exact totalSummandIso_of_singleColumn_d K p q h
    rw [hstep]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Linear.comp_units_smul,
      smul_smul, pow_succ]
  · apply ((K.X p).isZero_extend_X (e) i (fun q he ↦ by
      change p + q = i at he
      omega)).eq_of_src

/-- The total cohomology of a single column in bidegree `(p,q)` is its
ordinary vertical cohomology in degree `q`. -/
def totalHomologyIso_singleColumn (q : ℕ) :
    (T).homology (p + q) ≅ (K.X p).homology q :=
  HomologicalComplex.homologyMapIso (totalIso_singleColumn K p h).symm (p + q) ≪≫
    (K.X p).extendHomologyIso (e) (j := q) rfl

end Representations

end ClassicalFPP
