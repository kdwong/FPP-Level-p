import ClassicalFPP.PairComplex
import Mathlib.Algebra.Homology.TotalComplex
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.Algebra.Homology.HomologicalComplexAbelian

/-! Augmentations of first-quadrant double complexes of algebraic pairs. -/

noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open scoped BigOperators ZeroObject

namespace ClassicalFPP

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
instance cochainNatTotalSigns : (ComplexShape.up ℕ).TensorSigns where
  ε' := MonoidHom.mk' (fun (i : ℕ) ↦ (-1 : ℤˣ) ^ i) (pow_add (-1 : ℤˣ))
  rel_add p q r (hpq : p + 1 = q) := by dsimp; omega
  add_rel p q r (hpq : p + 1 = q) := by dsimp; omega
  ε'_succ := by
    rintro p _ rfl
    change (-1 : ℤˣ) ^ (p + 1) = -((-1 : ℤˣ) ^ p)
    rw [pow_succ, mul_neg, mul_one]

end ClassicalFPP

namespace ClassicalFPP.Representations

universe u

variable {A g : Type*} [CommRing A] [Bialgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates A g} [P.Presentation]

set_option hygiene false in
local notation "C" => Representations.{u} P
local notation "s" => ComplexShape.up ℕ

private theorem cochainNat_prev (n : ℕ) : (s).prev n = n.pred := by
  cases n with
  | zero => exact (s).prev_eq_self' 0 (fun j (h : j + 1 = 0) ↦ by omega)
  | succ n => exact (s).prev_eq' (show (s).Rel n (n + 1) from rfl)

/-- The bidegrees in a fixed total degree. -/
abbrev NatCochainDiagonal (n : ℕ) := {a : ℕ × ℕ // a.1 + a.2 = n}

instance (n : ℕ) : Finite (NatCochainDiagonal n) := by
  let f (a : NatCochainDiagonal n) : Fin (n + 1) :=
    ⟨a.val.1, by have h := a.property; omega⟩
  exact Finite.of_injective f (fun a b h ↦ by
    have hp : a.val.1 = b.val.1 := congrArg Fin.val h
    have ha := a.property
    have hb := b.property
    exact Subtype.ext (Prod.ext hp (by omega)))

/-- The horizontal successors and the term with horizontal degree zero
partition the next diagonal. -/
def natCochainDiagonalHorizontalSucc (n : ℕ) :
    Option (NatCochainDiagonal n) ≃ NatCochainDiagonal (n + 1) where
  toFun
    | none => ⟨(0, n + 1), Nat.zero_add _⟩
    | some a => ⟨(a.val.1 + 1, a.val.2), by have ha := a.property; omega⟩
  invFun a :=
    if h : a.val.1 = 0 then none
    else some ⟨(a.val.1 - 1, a.val.2), by have ha := a.property; omega⟩
  left_inv a := by
    cases a with
    | none => simp
    | some a =>
      simp
  right_inv a := by
    have ha := a.property
    dsimp only
    by_cases h : a.val.1 = 0
    · simp only [dif_pos h]
      apply Subtype.ext
      exact Prod.ext h.symm (show n + 1 = a.val.2 by omega)
    · simp only [dif_neg h]
      apply Subtype.ext
      exact Prod.ext (show a.val.1 - 1 + 1 = a.val.1 by omega) rfl

/-- The vertical successors and the term with vertical degree zero
partition the next diagonal. -/
def natCochainDiagonalVerticalSucc (n : ℕ) :
    Option (NatCochainDiagonal n) ≃ NatCochainDiagonal (n + 1) where
  toFun
    | none => ⟨(n + 1, 0), Nat.add_zero _⟩
    | some a => ⟨(a.val.1, a.val.2 + 1), by have ha := a.property; omega⟩
  invFun a :=
    if h : a.val.2 = 0 then none
    else some ⟨(a.val.1, a.val.2 - 1), by have ha := a.property; omega⟩
  left_inv a := by
    cases a with
    | none => simp
    | some a =>
      simp
  right_inv a := by
    have ha := a.property
    dsimp only
    by_cases h : a.val.2 = 0
    · simp only [dif_pos h]
      apply Subtype.ext
      exact Prod.ext (show n + 1 = a.val.1 by omega) h.symm
    · simp only [dif_neg h]
      apply Subtype.ext
      exact Prod.ext rfl (show a.val.2 - 1 + 1 = a.val.2 by omega)

/-- Sum the horizontal and vertical components of the next diagonal
over their respective preceding indices. -/
theorem sum_natCochainDiagonal_components (n : ℕ) {V : Type*} [AddCommMonoid V]
    (H G : NatCochainDiagonal (n + 1) → V)
    (hH : H ((natCochainDiagonalHorizontalSucc n) none) = 0)
    (hG : G ((natCochainDiagonalVerticalSucc n) none) = 0) :
    letI := Fintype.ofFinite (NatCochainDiagonal (n + 1))
    letI := Fintype.ofFinite (NatCochainDiagonal n)
    (∑ a, (H a + G a)) =
      ∑ a : NatCochainDiagonal n,
        (H ((natCochainDiagonalHorizontalSucc n) (some a)) +
          G ((natCochainDiagonalVerticalSucc n) (some a))) := by
  classical
  letI := Fintype.ofFinite (NatCochainDiagonal (n + 1))
  letI := Fintype.ofFinite (NatCochainDiagonal n)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  congr 1
  · rw [← (natCochainDiagonalHorizontalSucc n).sum_comp H, Fintype.sum_option, hH, zero_add]
  · rw [← (natCochainDiagonalVerticalSucc n).sum_comp G, Fintype.sum_option, hG, zero_add]

/-- Each diagonal is finite, so the total complex uses only finite
coproducts in the category of pairs. -/
theorem hasTotal_natCochain (K : HomologicalComplex₂ C s s) : K.HasTotal s := by
  intro n
  letI : Finite ((ComplexShape.π (s) (s) (s)) ⁻¹' ({n} : Set ℕ)) :=
    inferInstanceAs (Finite (NatCochainDiagonal n))
  letI : HasFiniteBiproducts C := Abelian.hasFiniteBiproducts
  infer_instance

attribute [local instance] hasTotal_natCochain

instance : (HomologicalComplex₂.totalFunctor C s s s).Additive where
  map_add {X Y} f g := by
    apply HomologicalComplex.hom_ext
    intro n
    apply HomologicalComplex₂.total.hom_ext s
    intro p q h
    change X.ιTotal s p q n h ≫ (HomologicalComplex₂.total.map (f + g) s).f n =
      X.ιTotal s p q n h ≫ ((HomologicalComplex₂.total.map f s).f n +
        (HomologicalComplex₂.total.map g s).f n)
    rw [Preadditive.comp_add]
    simp only [HomologicalComplex₂.ιTotal_map]
    change ((f.f p).f q + (g.f p).f q) ≫ _ = _
    rw [Preadditive.add_comp]

variable (K : HomologicalComplex₂ C s s)

local notation "Tot" => K.total s
local notation:max "V" n:arg => ((Tot).X n).V
local notation:max "D" n:arg => linearMap ((Tot).d n (n + 1))
local notation:max "N" n:arg => NatCochainDiagonal n

private abbrev diagonalTerm {n : ℕ} (a : N n) : C :=
  (K.X a.val.1).X a.val.2

private abbrev diagonalInclusion {n : ℕ} (a : N n) : (diagonalTerm K) a ⟶ (Tot).X n :=
  K.ιTotal s a.val.1 a.val.2 n a.property

private def diagonalProjection {n : ℕ} (a : N n) : (Tot).X n ⟶ (diagonalTerm K) a := by
  classical
  refine K.totalDesc (c₁₂ := s) (fun p q hpq ↦ ?_)
  exact if h : (⟨(p,q),hpq⟩ : N n) = a then eqToHom (congrArg (diagonalTerm K) h) else 0

private theorem diagonalInclusion_projection {n : ℕ} (a : N n) :
    (diagonalInclusion K) a ≫ (diagonalProjection K) a = 𝟙 _ := by
  classical
  simp [diagonalProjection, diagonalInclusion]

private theorem diagonalInclusion_projection_of_ne {n : ℕ} {a b : N n} (h : a ≠ b) :
    (diagonalInclusion K) a ≫ (diagonalProjection K) b = 0 := by
  classical
  simp [diagonalProjection, diagonalInclusion, h]

private theorem diagonalProjection_reconstruct (n : ℕ) :
    letI := Fintype.ofFinite (N n)
    (∑ a : N n, (diagonalProjection K) a ≫ (diagonalInclusion K) a) = 𝟙 ((Tot).X n) := by
  classical
  letI := Fintype.ofFinite (N n)
  apply HomologicalComplex₂.total.hom_ext s
  intro p q h
  let a : N n := ⟨(p,q),h⟩
  change (diagonalInclusion K) a ≫ (∑ b : N n, (diagonalProjection K) b ≫
    (diagonalInclusion K) b) = (diagonalInclusion K) a ≫ 𝟙 _
  rw [Preadditive.comp_sum, Category.comp_id, Finset.sum_eq_single a]
  · rw [← Category.assoc, (diagonalInclusion_projection K), Category.id_comp]
  · intro b _ hb
    rw [← Category.assoc, (diagonalInclusion_projection_of_ne K) (Ne.symm hb), zero_comp]
  · intro h
    exact (h (Finset.mem_univ a)).elim

private theorem diagonalProjection_map {L : HomologicalComplex₂ C s s}
    (f : K ⟶ L) {n : ℕ} (a : N n) :
    (HomologicalComplex₂.total.map f s).f n ≫ (diagonalProjection L) a =
      (diagonalProjection K) a ≫ (f.f a.val.1).f a.val.2 := by
  apply HomologicalComplex₂.total.hom_ext s
  intro p q h
  let b : N n := ⟨(p, q), h⟩
  change (diagonalInclusion K) b ≫ (HomologicalComplex₂.total.map f s).f n ≫
      (diagonalProjection L) a = (diagonalInclusion K) b ≫ (diagonalProjection K) a ≫ _
  rw [← Category.assoc, HomologicalComplex₂.ιTotal_map, Category.assoc, ← Category.assoc]
  change (((f.f b.val.1).f b.val.2) ≫ (diagonalInclusion L) b) ≫
      (diagonalProjection L) a = ((diagonalInclusion K) b ≫ (diagonalProjection K) a) ≫ _
  rw [Category.assoc]
  by_cases hba : b = a
  · rw [hba, (diagonalInclusion_projection L), (diagonalInclusion_projection K), Category.comp_id,
      Category.id_comp]
  · rw [(diagonalInclusion_projection_of_ne L) hba, (diagonalInclusion_projection_of_ne K) hba,
      comp_zero, zero_comp]

private theorem diagonalSum_projections (n : ℕ) (x : V n) :
    letI := Fintype.ofFinite (N n)
    ∑ a : N n, linearMap ((diagonalInclusion K) a) (linearMap ((diagonalProjection K) a) x) = x := by
  classical
  letI := Fintype.ofFinite (N n)
  let F : ((Tot).X n ⟶ (Tot).X n) →+ (V n →ₗ[ℂ] V n) :=
    { toFun := linearMap, map_add' := linearMap_add, map_zero' := linearMap_zero _ _ }
  have h := LinearMap.congr_fun (congrArg F ((diagonalProjection_reconstruct K) n)) x
  rw [map_sum] at h
  change (∑ a : N n, linearMap ((diagonalProjection K) a ≫ (diagonalInclusion K) a)) x =
    linearMap (𝟙 ((Tot).X n)) x at h
  simpa only [LinearMap.sum_apply, linearMap_comp, LinearMap.comp_apply, linearMap_id,
    LinearMap.id_apply] using h

/-- A degreewise short exact sequence of first-quadrant double complexes
gives a short exact sequence of their total complexes. -/
theorem total_shortExact_of_bidegrees
    (S : ShortComplex (HomologicalComplex₂ C s s))
    (hS : ∀ p q, ((S.map (HomologicalComplex.eval _ _ p)).map
        (HomologicalComplex.eval _ _ q)).ShortExact) :
    (S.map (HomologicalComplex₂.totalFunctor C s s s)).ShortExact := by
  classical
  apply (HomologicalComplex.shortExact_iff_degreewise_shortExact _).mpr
  intro n
  letI := Fintype.ofFinite (N n)
  let A := S.X₁
  let B := S.X₂
  let E := S.X₃
  let T := (S.map (HomologicalComplex₂.totalFunctor C s s s)).map (HomologicalComplex.eval _ _ n)
  let R (a : N n) := (S.map (HomologicalComplex.eval _ _ a.val.1)).map
    (HomologicalComplex.eval _ _ a.val.2)
  have hR (a : N n) : (R a).ShortExact := hS a.val.1 a.val.2
  have mapSum {M L : HomologicalComplex₂ C s s} (f : M ⟶ L)
      (z : ∀ a : N n, ((diagonalTerm M) a).V) :
      linearMap ((HomologicalComplex₂.total.map f s).f n)
        (∑ a : N n, linearMap ((diagonalInclusion M) a) (z a)) =
        ∑ a : N n, linearMap ((diagonalInclusion L) a) (linearMap ((f.f a.val.1).f a.val.2) (z a)) := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro a _
    exact LinearMap.congr_fun (congrArg linearMap
      (HomologicalComplex₂.ιTotal_map _ _ f s a.val.1 a.val.2 n a.property)) (z a)
  have mapProj {M L : HomologicalComplex₂ C s s} (f : M ⟶ L)
      (a : N n) (x : ((M.total s).X n).V) :
      linearMap ((diagonalProjection L) a) (linearMap ((HomologicalComplex₂.total.map f s).f n) x) =
        linearMap ((f.f a.val.1).f a.val.2) (linearMap ((diagonalProjection M) a) x) :=
    LinearMap.congr_fun (congrArg linearMap ((diagonalProjection_map M) f a)) x
  have hinj : Function.Injective (linearMap T.f) := by
    intro x y hxy
    rw [← (diagonalSum_projections A) n x, ← (diagonalSum_projections A) n y]
    apply Finset.sum_congr rfl
    intro a _
    letI := (hR a).mono_f
    apply congrArg (linearMap ((diagonalInclusion A) a))
    apply injective_of_mono (R a).f
    exact (mapProj S.f a x).symm.trans ((congrArg (linearMap ((diagonalProjection B) a)) hxy).trans
      (mapProj S.f a y))
  have hsur : Function.Surjective (linearMap T.g) := by
    intro x
    have hs (a : N n) : Function.Surjective (linearMap (R a).g) := by
      letI := (hR a).epi_g
      exact surjective_of_epi _
    choose y hy using fun a ↦ hs a (linearMap ((diagonalProjection E) a) x)
    refine ⟨∑ a : N n, linearMap ((diagonalInclusion B) a) (y a), ?_⟩
    change linearMap ((HomologicalComplex₂.total.map S.g s).f n) _ = x
    refine (mapSum S.g y).trans ?_
    rw [← (diagonalSum_projections E) n x]
    apply Finset.sum_congr rfl
    intro a _
    exact congrArg (linearMap ((diagonalInclusion E) a)) (hy a)
  refine ShortComplex.ShortExact.mk' (shortComplex_exact_of_range T ?_)
    (mono_of_injective _ hinj) (epi_of_surjective _ hsur)
  apply le_antisymm
    (LinearMap.range_le_ker_iff.mpr (congrArg linearMap T.zero))
  intro x hx
  have hb (a : N n) : linearMap ((diagonalProjection B) a) x ∈ LinearMap.range (linearMap (R a).f) := by
    rw [(shortComplex_exact_iff_range (R a)).mp (hR a).exact]
    change linearMap ((S.g.f a.val.1).f a.val.2) (linearMap ((diagonalProjection B) a) x) = 0
    refine (mapProj S.g a x).symm.trans ?_
    rw [show linearMap ((HomologicalComplex₂.total.map S.g s).f n) x = 0
      from LinearMap.mem_ker.mp hx, map_zero]
  choose y hy using hb
  refine ⟨∑ a : N n, linearMap ((diagonalInclusion A) a) (y a), ?_⟩
  change linearMap ((HomologicalComplex₂.total.map S.f s).f n) _ = x
  refine (mapSum S.f y).trans ?_
  rw [← (diagonalSum_projections B) n x]
  apply Finset.sum_congr rfl
  intro a _
  exact congrArg (linearMap ((diagonalInclusion B) a)) (hy a)

/-- The subspace supported in horizontal degrees strictly below the
given bound in a fixed total degree. -/
def totalColumnFiltration (n k : ℕ) : Submodule ℂ (V n) :=
  ⨆ a : N n, ⨆ (_ : a.val.1 < k), LinearMap.range (linearMap ((diagonalInclusion K) a))

local notation:max "Filt" n:arg k:arg => (totalColumnFiltration K) n k

private theorem inclusion_range_le_filtration {n k : ℕ} (a : N n) (h : a.val.1 < k) :
    LinearMap.range (linearMap ((diagonalInclusion K) a)) ≤ Filt n k :=
  le_iSup_of_le a (le_iSup_of_le h le_rfl)

private theorem filtration_mono (n : ℕ) {a b : ℕ} (hab : a ≤ b) : Filt n a ≤ Filt n b :=
  iSup₂_le fun q hq ↦ (inclusion_range_le_filtration K) q (hq.trans_le hab)

private theorem filtration_zero (n : ℕ) : Filt n 0 = ⊥ := by
  apply le_antisymm _ bot_le
  exact iSup₂_le fun a h ↦ (Nat.not_lt_zero _ h).elim

private theorem filtration_full (n : ℕ) : Filt n (n + 1) = ⊤ := by
  classical
  letI := Fintype.ofFinite (N n)
  apply top_unique
  intro z _
  let U : ((Tot).X n ⟶ (Tot).X n) →+ (V n →ₗ[ℂ] V n) :=
    { toFun := linearMap, map_add' := linearMap_add, map_zero' := linearMap_zero _ _ }
  have he := LinearMap.congr_fun
    (congrArg U ((diagonalProjection_reconstruct K) n)) z
  rw [map_sum] at he
  change (∑ a : N n, linearMap ((diagonalProjection K) a ≫ (diagonalInclusion K) a)) z =
    linearMap (𝟙 ((Tot).X n)) z at he
  simp only [LinearMap.sum_apply, linearMap_id, LinearMap.id_apply, linearMap_comp,
    LinearMap.comp_apply] at he
  rw [← he]
  refine Submodule.sum_mem _ (fun a _ ↦ ?_)
  have hp : a.val.1 < n + 1 := by have h := a.property; omega
  exact (inclusion_range_le_filtration K) a hp (LinearMap.mem_range_self _ _)

private theorem filtration_succ {n p q : ℕ} (h : p + q = n) :
    Filt n (p + 1) = Filt n p ⊔
      LinearMap.range (linearMap ((diagonalInclusion K) (⟨(p,q),h⟩ : N n))) := by
  let a : N n := ⟨(p,q),h⟩
  apply le_antisymm
  · apply iSup₂_le
    intro b hb
    by_cases hb' : b.val.1 < p
    · exact ((inclusion_range_le_filtration K) b hb').trans le_sup_left
    · have h₁ : b.val.1 = p := by omega
      have h₂ : b.val.2 = q := by have hr := b.property; omega
      have he : b = a := Subtype.ext (Prod.ext h₁ h₂)
      rw [he]
      exact le_sup_right
  · refine sup_le ((filtration_mono K) n (Nat.le_succ p)) ?_
    exact (inclusion_range_le_filtration K) a (Nat.lt_succ_self p)

private theorem projection_zero_on_filtration {n k : ℕ} (a : N n) (h : k ≤ a.val.1)
    {z : V n} (hz : z ∈ Filt n k) :
    linearMap ((diagonalProjection K) a) z = 0 := by
  have hle : Filt n k ≤ LinearMap.ker (linearMap ((diagonalProjection K) a)) := by
    apply iSup₂_le
    intro b hb
    rw [LinearMap.range_le_ker_iff, ← linearMap_comp,
      (diagonalInclusion_projection_of_ne K), linearMap_zero]
    intro he
    subst b
    exact hb.not_ge h
  exact LinearMap.mem_ker.mp (hle hz)

private abbrev horizontalIndex {n : ℕ} (a : N n) : N (n + 1) :=
  ⟨(a.val.1 + 1, a.val.2), by have h := a.property; omega⟩

private abbrev verticalIndex {n : ℕ} (a : N n) : N (n + 1) :=
  ⟨(a.val.1, a.val.2 + 1), by have h := a.property; omega⟩

private abbrev horizontalMorphism {n : ℕ} (a : N n) :
    (diagonalTerm K) a ⟶ (diagonalTerm K) (horizontalIndex a) :=
  (K.d a.val.1 (a.val.1 + 1)).f a.val.2

private abbrev signedVerticalMorphism {n : ℕ} (a : N n) :
    (diagonalTerm K) a ⟶ (diagonalTerm K) (verticalIndex a) :=
  ComplexShape.ε₂ s s s a.val • (K.X a.val.1).d a.val.2 (a.val.2 + 1)

private theorem differential_inclusion {n : ℕ} (a : N n) :
    (diagonalInclusion K) a ≫ (Tot).d n (n + 1) =
      (horizontalMorphism K) a ≫ (diagonalInclusion K) (horizontalIndex a) +
        (signedVerticalMorphism K) a ≫ (diagonalInclusion K) (verticalIndex a) := by
  change (diagonalInclusion K) a ≫ (K.D₁ s n (n + 1) + K.D₂ s n (n + 1)) = _
  simp only [diagonalInclusion, Preadditive.comp_add, K.ι_D₁, K.ι_D₂]
  rw [K.d₁_eq s (by rfl) _ (n + 1) (horizontalIndex a).property,
    K.d₂_eq s _ (by rfl) (n + 1) (verticalIndex a).property]
  change (1 : ℤˣ) • _ + _ = _
  rw [one_smul, ← Linear.units_smul_comp]

/-- The differential of a sum of vectors in a total degree is the sum
of their horizontal and signed vertical differentials. -/
theorem total_differential_diagonal_sum (n : ℕ) :
    letI := Fintype.ofFinite (N n)
    ∀ z : ∀ a : N n, ((diagonalTerm K) a).V,
      D n (∑ a, linearMap ((diagonalInclusion K) a) (z a)) =
        ∑ a, (linearMap ((diagonalInclusion K) (horizontalIndex a))
                 (linearMap ((horizontalMorphism K) a) (z a)) +
               linearMap ((diagonalInclusion K) (verticalIndex a))
                 (linearMap ((signedVerticalMorphism K) a) (z a))) := by
  classical
  letI := Fintype.ofFinite (N n)
  intro z
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro a _
  exact LinearMap.congr_fun (congrArg linearMap ((differential_inclusion K) a)) (z a)

/-- In a double complex supported on one horizontal index, the only
nonzero summand of a diagonal is its term at that index. -/
def totalSummandIso_of_singleColumn (p q : ℕ)
    (h : ∀ i j, i ≠ p → IsZero ((K.X i).X j)) :
    (K.X p).X q ≅ (K.total s).X (p + q) := by
  let a : N (p + q) := ⟨(p, q), rfl⟩
  refine ⟨(diagonalInclusion K) a, (diagonalProjection K) a, (diagonalInclusion_projection K) a, ?_⟩
  apply HomologicalComplex₂.total.hom_ext s
  intro i j hij
  by_cases hi : i = p
  · subst i
    obtain rfl : j = q := Nat.add_left_cancel hij
    change (diagonalInclusion K) a ≫ (diagonalProjection K) a ≫ (diagonalInclusion K) a =
      (diagonalInclusion K) a ≫ 𝟙 _
    rw [← Category.assoc, (diagonalInclusion_projection K), Category.id_comp, Category.comp_id]
  · exact (h i j hi).eq_of_src _ _

/-- Below its only horizontal index, a double complex has zero total term. -/
theorem isZero_total_below_singleColumn {p n : ℕ} (hn : n < p)
    (h : ∀ i j, i ≠ p → IsZero ((K.X i).X j)) :
    IsZero ((K.total s).X n) := by
  rw [IsZero.iff_id_eq_zero]
  apply HomologicalComplex₂.total.hom_ext s
  intro i j hij
  have hi : i ≠ p := by change i + j = n at hij; omega
  exact (h i j hi).eq_of_src _ _

/-- On its only horizontal index the total differential is the signed
vertical differential. -/
theorem totalSummandIso_of_singleColumn_d (p q : ℕ)
    (h : ∀ i j, i ≠ p → IsZero ((K.X i).X j)) :
    ((totalSummandIso_of_singleColumn K) p q h).hom ≫ (K.total s).d (p + q) (p + q + 1) =
      ComplexShape.ε₂ s s s (p, q) •
        ((K.X p).d q (q + 1) ≫ K.ιTotal s p (q + 1) (p + q + 1)
          (by change p + (q + 1) = p + q + 1; omega)) := by
  let a : N (p + q) := ⟨(p, q), rfl⟩
  have h₀ : (K.d p (p + 1)).f q = 0 := (h (p + 1) q (by omega)).eq_of_tgt _ _
  change (diagonalInclusion K) a ≫ (K.total s).d (p + q) (p + q + 1) = _
  rw [(differential_inclusion K) a]
  change (K.d p (p + 1)).f q ≫ _ +
    (ComplexShape.ε₂ s s s (p, q) • (K.X p).d q (q + 1)) ≫ _ = _
  rw [h₀, zero_comp, zero_add, Linear.units_smul_comp]

/-- A vector in one summand that is closed in both directions gives a
cycle of the total complex. -/
theorem exists_total_cycle_of_closed_summand (p q : ℕ) (x : ((K.X p).X q).V)
    (hp : linearMap ((K.d p (p + 1)).f q) x = 0)
    (hq : linearMap ((K.X p).d q (q + 1)) x = 0) :
    ∃ z : ((Tot).cycles (p + q)).V,
      linearMap ((Tot).iCycles (p + q)) z =
        linearMap (K.ιTotal s p q (p + q) rfl) x := by
  let a : N (p + q) := ⟨(p,q), rfl⟩
  let y := linearMap (K.ιTotal s p q (p + q) rfl) x
  have hy : D (p + q) y = 0 := by
    have he := LinearMap.congr_fun (congrArg linearMap ((differential_inclusion K) a)) x
    have hv : linearMap ((signedVerticalMorphism K) a) x = 0 := by
      let F : (((K.X p).X q) ⟶ ((K.X p).X (q + 1))) →+
          (((K.X p).X q).V →ₗ[ℂ] ((K.X p).X (q + 1)).V) :=
        { toFun := linearMap, map_add' := linearMap_add, map_zero' := linearMap_zero _ _ }
      change F (ComplexShape.ε₂ s s s (p, q) • (K.X p).d q (q + 1)) x = 0
      rw [Units.smul_def, map_zsmul]
      change (↑(ComplexShape.ε₂ s s s (p, q)) : ℤ) •
        linearMap ((K.X p).d q (q + 1)) x = 0
      rw [hq, smul_zero]
    change D (p + q) y =
      linearMap ((diagonalInclusion K) (horizontalIndex a)) (linearMap ((K.d p (p + 1)).f q) x) +
        linearMap ((diagonalInclusion K) (verticalIndex a)) (linearMap ((signedVerticalMorphism K) a) x) at he
    rw [he, hp, hv, map_zero, map_zero, add_zero]
  let S := ShortComplex.mk ((Tot).iCycles (p + q)) ((Tot).d (p + q) (p + q + 1))
    ((Tot).iCycles_d (p + q) (p + q + 1))
  have he : S.Exact := ShortComplex.exact_of_f_is_kernel _
    ((Tot).cyclesIsKernel (p + q) (j := p + q + 1) ((s).next_eq' rfl))
  have hk : y ∈ LinearMap.ker (linearMap S.g) := LinearMap.mem_ker.mpr hy
  rw [← (shortComplex_exact_iff_range S).mp he] at hk
  exact hk

/-- An equality of vertical degrees changes only the presentation of
a summand of the total complex. -/
theorem total_inclusion_vertical_cast (n p q q' : ℕ)
    (hq : q = q') (h : p + q = n) (x : ((K.X p).X q).V) :
    linearMap (K.ιTotal s p q' n (by change p + q' = n; omega))
        (linearMap (eqToHom (congrArg (K.X p).X hq)) x) =
      linearMap (K.ιTotal s p q n h) x := by
  subst q'
  simp [linearMap_id]

/-- An equality of total degrees commutes with its summand inclusions. -/
theorem total_inclusion_degree_cast (n m p q : ℕ) (hn : n = m) (h : p + q = n) :
    K.ιTotal s p q n h ≫ eqToHom (congrArg (K.total s).X hn) =
      K.ιTotal s p q m (h.trans hn) := by
  subst m
  simp

/-- Place a finite diagonal in the total complex after increasing its
vertical degree by the fixed exterior degree. -/
def shiftedDiagonalSum (n r : ℕ)
    (z : ∀ a : N n, ((K.X a.val.1).X (a.val.2 + r)).V) : V (n + r) := by
  classical
  letI := Fintype.ofFinite (N n)
  exact ∑ a : N n, linearMap (K.ιTotal s a.val.1 (a.val.2 + r) (n + r)
    (by change a.val.1 + (a.val.2 + r) = n + r; have ha := a.property; omega)) (z a)

/-- The differential of a shifted diagonal has its two contributions
in the shifted horizontal and vertical successors. -/
theorem shiftedDiagonalSum_d (n r : ℕ)
    (z : ∀ a : N n, ((K.X a.val.1).X (a.val.2 + r)).V) :
    letI := Fintype.ofFinite (N n)
    D (n + r) ((shiftedDiagonalSum K) n r z) =
      ∑ a : N n,
        (linearMap (K.ιTotal s (a.val.1 + 1) (a.val.2 + r) (n + r + 1)
            (by
              change a.val.1 + 1 + (a.val.2 + r) = n + r + 1
              have ha := a.property
              omega))
          (linearMap ((K.d a.val.1 (a.val.1 + 1)).f (a.val.2 + r)) (z a)) +
        linearMap (K.ιTotal s a.val.1 (a.val.2 + r + 1) (n + r + 1)
            (by
              change a.val.1 + (a.val.2 + r + 1) = n + r + 1
              have ha := a.property
              omega))
          (linearMap (ComplexShape.ε₂ s s s (a.val.1, a.val.2 + r) •
            (K.X a.val.1).d (a.val.2 + r) (a.val.2 + r + 1)) (z a))) := by
  classical
  letI := Fintype.ofFinite (N n)
  rw [shiftedDiagonalSum, map_sum]
  apply Finset.sum_congr rfl
  intro a _
  let b : N (n + r) := ⟨(a.val.1, a.val.2 + r), by have ha := a.property; omega⟩
  exact LinearMap.congr_fun (congrArg linearMap ((differential_inclusion K) b)) (z a)

/-- A pair of total cycles has the same cohomology class if their
difference is the differential of a specified vector. -/
theorem total_class_eq_of_difference {n : ℕ} (z z' : ((K.total s).cycles (n + 1)).V)
    (b : V n)
    (h : linearMap ((Tot).iCycles (n + 1)) z -
      linearMap ((Tot).iCycles (n + 1)) z' = D n b) :
    linearMap ((Tot).homologyπ (n + 1)) z =
      linearMap ((Tot).homologyπ (n + 1)) z' := by
  let q := (Tot).toCycles n (n + 1)
  have hq : linearMap q b = z - z' := by
    apply injective_of_mono ((Tot).iCycles (n + 1))
    rw [map_sub, h]
    change linearMap (q ≫ (Tot).iCycles (n + 1)) b = _
    rw [HomologicalComplex.toCycles_i]
  have hz := LinearMap.congr_fun
    (congrArg linearMap ((Tot).toCycles_comp_homologyπ n (n + 1))) b
  change linearMap ((Tot).homologyπ (n + 1)) (linearMap q b) = 0 at hz
  rw [hq, map_sub] at hz
  exact sub_eq_zero.mp hz

/-- Subtracting a total boundary from a cycle preserves its class. -/
theorem exists_total_cycle_of_sub_boundary {n : ℕ} (z : ((K.total s).cycles (n + 1)).V)
    (x : V (n + 1)) (b : V n)
    (h : linearMap ((Tot).iCycles (n + 1)) z - x = D n b) :
    ∃ z' : ((K.total s).cycles (n + 1)).V,
      linearMap ((Tot).iCycles (n + 1)) z' = x ∧
      linearMap ((Tot).homologyπ (n + 1)) z' = linearMap ((Tot).homologyπ (n + 1)) z := by
  let z' := z - linearMap ((Tot).toCycles n (n + 1)) b
  have hz' : linearMap ((Tot).iCycles (n + 1)) z' = x := by
    dsimp only [z']
    rw [map_sub]
    change linearMap ((Tot).iCycles (n + 1)) z -
      linearMap ((Tot).toCycles n (n + 1) ≫ (Tot).iCycles (n + 1)) b = x
    rw [HomologicalComplex.toCycles_i, ← h, sub_sub_cancel]
  exact ⟨z', hz', ((total_class_eq_of_difference K) z z' b (by rwa [hz'])).symm⟩

private theorem differential_filtration (n k : ℕ) {z : V n} (hz : z ∈ Filt n k) :
    D n z ∈ Filt (n + 1) (k + 1) := by
  have hle : Filt n k ≤ (Filt (n + 1) (k + 1)).comap (D n) := by
    apply iSup₂_le
    intro a ha
    rintro _ ⟨v, rfl⟩
    change linearMap ((diagonalInclusion K) a ≫ (Tot).d n (n + 1)) v ∈ Filt (n + 1) (k + 1)
    rw [(differential_inclusion K),
      linearMap_add, LinearMap.add_apply, linearMap_comp, linearMap_comp,
      LinearMap.comp_apply, LinearMap.comp_apply]
    exact Submodule.add_mem _
      ((inclusion_range_le_filtration K) _ (Nat.succ_lt_succ ha) (LinearMap.mem_range_self _ _))
      ((inclusion_range_le_filtration K) (verticalIndex a)
        (ha.trans (Nat.lt_succ_self _)) (LinearMap.mem_range_self _ _))
  exact hle hz

private theorem horizontal_projection_differential {n : ℕ} (a : N n)
    (v : ((diagonalTerm K) a).V) :
    linearMap ((diagonalProjection K) (horizontalIndex a))
      (D n (linearMap ((diagonalInclusion K) a) v)) = linearMap ((horizontalMorphism K) a) v := by
  have hne : verticalIndex a ≠ horizontalIndex a := by
    intro he
    have h := congrArg (fun c : N (n + 1) ↦ c.val.1) he
    change a.val.1 = a.val.1 + 1 at h
    omega
  have he : ((diagonalInclusion K) a ≫ (Tot).d n (n + 1)) ≫
      (diagonalProjection K) (horizontalIndex a) = (horizontalMorphism K) a := by
    rw [(differential_inclusion K), Preadditive.add_comp, Category.assoc,
      (diagonalInclusion_projection K), Category.comp_id,
      Category.assoc, (diagonalInclusion_projection_of_ne K) hne, comp_zero, add_zero]
  simpa only [linearMap_comp, LinearMap.comp_apply] using
    LinearMap.congr_fun (congrArg linearMap he) v

private theorem reduce_one_column (n p q : ℕ) (hpq : p + q = n)
    (hExact : Function.Exact (linearMap ((K.d p (p + 1)).f q))
      (linearMap ((K.d (p + 1) (p + 2)).f q)))
    (z : V (n + 1)) (hz : z ∈ Filt (n + 1) (p + 2))
    (hd : D (n + 1) z ∈ Filt (n + 2) (p + 2)) :
    ∃ w : V n, z - D n w ∈ Filt (n + 1) (p + 1) := by
  let a : N n := ⟨(p,q),hpq⟩
  let b := horizontalIndex a
  let c := horizontalIndex b
  have hb : p + 1 + q = n + 1 := b.property
  rw [(filtration_succ K) hb] at hz
  obtain ⟨l, hl, u, ⟨v, rfl⟩, hdec⟩ := Submodule.mem_sup.mp hz
  have hdl : D (n + 1) l ∈ Filt (n + 2) (p + 2) :=
    (differential_filtration K) _ _ hl
  have hprojz := (projection_zero_on_filtration K) c (by rfl : p + 2 ≤ c.val.1) hd
  have hprojl := (projection_zero_on_filtration K) c (by rfl : p + 2 ≤ c.val.1) hdl
  have hv : linearMap ((horizontalMorphism K) b) v = 0 := by
    rw [← hdec, map_add, map_add, hprojl, zero_add,
      (horizontal_projection_differential K)] at hprojz
    exact hprojz
  obtain ⟨x, hx⟩ := (hExact v).mp hv
  refine ⟨linearMap ((diagonalInclusion K) a) x, ?_⟩
  have he := LinearMap.congr_fun (congrArg linearMap ((differential_inclusion K) a)) x
  simp only [linearMap_comp, LinearMap.comp_apply, linearMap_add, LinearMap.add_apply] at he
  change D n (linearMap ((diagonalInclusion K) a) x) =
    linearMap ((diagonalInclusion K) b) (linearMap ((horizontalMorphism K) a) x) +
      linearMap ((diagonalInclusion K) (verticalIndex a)) (linearMap ((signedVerticalMorphism K) a) x) at he
  rw [show linearMap ((horizontalMorphism K) a) x = v from hx] at he
  rw [← hdec, he]
  have hr : linearMap ((diagonalInclusion K) (verticalIndex a))
      (linearMap ((signedVerticalMorphism K) a) x) ∈ Filt (n + 1) (p + 1) :=
    (inclusion_range_le_filtration K) _ (Nat.lt_succ_self p) (LinearMap.mem_range_self _ _)
  exact (by
    convert Submodule.sub_mem _ hl hr using 1 <;> abel)

private theorem total_differential_boundary (n : ℕ) (w : V n.pred) :
    D n (linearMap ((Tot).d n.pred n) w) = 0 := by
  rw [← LinearMap.comp_apply, ← linearMap_comp, (Tot).d_comp_d, linearMap_zero,
    LinearMap.zero_apply]

/-- In any total degree, a vector whose differential is supported in
column zero is congruent modulo total boundaries to a vector supported
in column zero, if the positive horizontal degrees are exact. -/
theorem total_reduce_to_firstColumn
    (hExact : ∀ p q, Function.Exact (linearMap ((K.d p (p + 1)).f q))
      (linearMap ((K.d (p + 1) (p + 2)).f q)))
    (n : ℕ) (z : V n) (hd : D n z ∈ Filt (n + 1) 1) :
    ∃ w : V n.pred, z - linearMap ((Tot).d n.pred n) w ∈ Filt n 1 := by
  cases n with
  | zero =>
    refine ⟨0, ?_⟩
    rw [map_zero, sub_zero, (filtration_full K) 0]
    exact Submodule.mem_top
  | succ n =>
    have hreduce (p : ℕ) (hp : p ≤ n + 1) (v : V (n + 1))
        (hv : v ∈ Filt (n + 1) (p + 1)) (hDv : D (n + 1) v ∈ Filt (n + 2) 1) :
        ∃ w : V n, v - D n w ∈ Filt (n + 1) 1 := by
      induction p generalizing v with
      | zero => exact ⟨0, by simpa using hv⟩
      | succ p ih =>
        have hp' : p ≤ n := by omega
        have hdegree : p + (n - p) = n := by omega
        obtain ⟨u, hu⟩ := (reduce_one_column K) n p (n - p) hdegree (hExact p (n - p)) v hv
          ((filtration_mono K) _ (by omega : 1 ≤ p + 2) hDv)
        have hdu : D (n + 1) (v - D n u) ∈ Filt (n + 2) 1 := by
          rw [map_sub]
          have hdd := (total_differential_boundary K) (n + 1) u
          change D (n + 1) (D n u) = 0 at hdd
          rw [hdd, sub_zero]
          exact hDv
        obtain ⟨w, hw⟩ := ih (by omega) _ hu hdu
        exact ⟨u + w, by simpa only [map_add, sub_sub] using hw⟩
    exact hreduce (n + 1) le_rfl z (by rw [(filtration_full K) (n + 1)]; exact Submodule.mem_top) hd

section Augmentation

variable {E : CochainComplex C ℕ} (f : E ⟶ K.total (ComplexShape.up ℕ))
  (a : ∀ n, E.X n ⟶ (K.X 0).X n)
  (hf : ∀ n, f.f n = a n ≫ (diagonalInclusion K) (⟨(0,n),Nat.zero_add n⟩ : N n))

include f hf

local notation:max "e" n:arg => linearMap (f.f n)
local notation:max "δ" n:arg => linearMap (E.d n (n + 1))

private theorem augmented_column_range (n : ℕ) (v : (E.X n).V) : e n v ∈ Filt n 1 := by
  rw [hf, linearMap_comp, LinearMap.comp_apply]
  exact (inclusion_range_le_filtration K) _ (by decide : (0 : ℕ) < 1) (LinearMap.mem_range_self _ _)

private theorem augmentation_linearMap_injective
    (ha : ∀ n, Function.Injective (linearMap (a n))) (n : ℕ) :
    Function.Injective (e n) := by
  intro v w he
  rw [hf, linearMap_comp, LinearMap.comp_apply, LinearMap.comp_apply] at he
  have hproj := (diagonalInclusion_projection K) (⟨(0,n),Nat.zero_add n⟩ : N n)
  have hleft (x : ((K.X 0).X n).V) :
      linearMap ((diagonalProjection K) (⟨(0,n),Nat.zero_add n⟩ : N n))
        (linearMap ((diagonalInclusion K) (⟨(0,n),Nat.zero_add n⟩ : N n)) x) = x := by
    simpa only [linearMap_comp, LinearMap.comp_apply, linearMap_id, LinearMap.id_apply] using
      LinearMap.congr_fun (congrArg linearMap hproj) x
  apply ha n
  simpa only [hleft] using congrArg (linearMap ((diagonalProjection K)
    (⟨(0,n),Nat.zero_add n⟩ : N n))) he

private theorem firstColumn_lift
    (hzero : ∀ q, Function.Exact (linearMap (a q)) (linearMap ((K.d 0 1).f q)))
    (n : ℕ) {z : V n} (hz : z ∈ Filt n 1) (hd : D n z ∈ Filt (n + 1) 1) :
    ∃ v : (E.X n).V, e n v = z := by
  let b : N n := ⟨(0,n),Nat.zero_add n⟩
  have hr : Filt n 1 = LinearMap.range (linearMap ((diagonalInclusion K) b)) := by
    rw [(filtration_succ K) (Nat.zero_add n), (filtration_zero K), bot_sup_eq]
  rw [hr] at hz
  obtain ⟨u,rfl⟩ := hz
  have hh := (projection_zero_on_filtration K) (horizontalIndex b)
    (by rfl : 1 ≤ (horizontalIndex b).val.1) hd
  rw [(horizontal_projection_differential K)] at hh
  obtain ⟨v,hv⟩ := (hzero n u).mp hh
  refine ⟨v, ?_⟩
  rw [hf, linearMap_comp, LinearMap.comp_apply, hv]

omit hf in
private theorem augmentation_comm (n : ℕ) (v : (E.X n).V) :
    D n (e n v) = e (n + 1) (δ n v) := by
  simpa only [linearMap_comp, LinearMap.comp_apply] using
    LinearMap.congr_fun (congrArg linearMap (f.comm n (n + 1))) v

/-- Every total cycle differs from an augmented cycle by a total
boundary. -/
theorem total_cycle_lift
    (ha : ∀ n, Function.Injective (linearMap (a n)))
    (hzero : ∀ q, Function.Exact (linearMap (a q)) (linearMap ((K.d 0 1).f q)))
    (hExact : ∀ p q, Function.Exact (linearMap ((K.d p (p + 1)).f q))
      (linearMap ((K.d (p + 1) (p + 2)).f q)))
    (n : ℕ) (z : V n) (hz : D n z = 0) :
    ∃ (v : (E.X n).V) (w : V n.pred), δ n v = 0 ∧
      z - linearMap ((Tot).d n.pred n) w = e n v := by
  obtain ⟨w, hw⟩ := (total_reduce_to_firstColumn K) hExact n z
    (by rw [hz]; exact Submodule.zero_mem _)
  have hd : D n (z - linearMap ((Tot).d n.pred n) w) = 0 := by
    rw [map_sub, hz, (total_differential_boundary K), sub_self]
  obtain ⟨v, hv⟩ := (firstColumn_lift K) f a hf hzero n hw
    (by rw [hd]; exact Submodule.zero_mem _)
  refine ⟨v, w, (augmentation_linearMap_injective K) f a hf ha (n + 1) ?_, hv.symm⟩
  rw [← (augmentation_comm K) f n, hv, hd, map_zero]

/-- An augmented vector that is a total boundary is already a
boundary in the augmented cochain complex. -/
theorem augmentation_reflects_boundary
    (ha : ∀ n, Function.Injective (linearMap (a n)))
    (hzero : ∀ q, Function.Exact (linearMap (a q)) (linearMap ((K.d 0 1).f q)))
    (hExact : ∀ p q, Function.Exact (linearMap ((K.d p (p + 1)).f q))
      (linearMap ((K.d (p + 1) (p + 2)).f q)))
    (n : ℕ) (v : (E.X n).V) (w : V n.pred)
    (hw : linearMap ((Tot).d n.pred n) w = e n v) :
    ∃ u : (E.X n.pred).V, linearMap (E.d n.pred n) u = v := by
  cases n with
  | zero =>
    have hTd : (Tot).d 0 0 = 0 := (Tot).shape _ _ (by decide)
    have hv : v = 0 := (augmentation_linearMap_injective K) f a hf ha 0 (by
      rw [← hw]
      change linearMap ((Tot).d 0 0) w = e 0 (0 : (E.X 0).V)
      rw [hTd, linearMap_zero, LinearMap.zero_apply, map_zero])
    exact ⟨0, by rw [map_zero, hv]⟩
  | succ n =>
    change V n at w
    change D n w = e (n + 1) v at hw
    have hDw : D n w ∈ Filt (n + 1) 1 := by
      rw [hw]
      exact (augmented_column_range K) f a hf (n + 1) v
    obtain ⟨t, ht⟩ := (total_reduce_to_firstColumn K) hExact n w hDw
    have he : D n (w - linearMap ((Tot).d n.pred n) t) = e (n + 1) v := by
      rw [map_sub, hw, (total_differential_boundary K), sub_zero]
    obtain ⟨u, hu⟩ := (firstColumn_lift K) f a hf hzero n ht
      (by rw [he, ← hw]; exact hDw)
    refine ⟨u, (augmentation_linearMap_injective K) f a hf ha (n + 1) ?_⟩
    change e (n + 1) (δ n u) = e (n + 1) v
    rw [← (augmentation_comm K) f n, hu, he]

omit f hf in
private theorem range_cochain_iCycles (J : CochainComplex C ℕ) (n : ℕ) :
    LinearMap.range (linearMap (J.iCycles n)) = LinearMap.ker (linearMap (J.d n (n + 1))) := by
  let S := ShortComplex.mk (J.iCycles n) (J.d n (n + 1)) (J.iCycles_d n (n + 1))
  exact (shortComplex_exact_iff_range S).mp
    (ShortComplex.exact_of_f_is_kernel S (J.cyclesIsKernel n (j := n + 1) ((s).next_eq' rfl)))

omit f hf in
private theorem ker_cochain_homologyπ (J : CochainComplex C ℕ) (n : ℕ) :
    LinearMap.ker (linearMap (J.homologyπ n)) =
      LinearMap.range (linearMap (J.toCycles n.pred n)) := by
  let S := ShortComplex.mk (J.toCycles n.pred n) (J.homologyπ n)
    (J.toCycles_comp_homologyπ n.pred n)
  exact ((shortComplex_exact_iff_range S).mp (ShortComplex.exact_of_g_is_cokernel S
    (J.homologyIsCokernel n.pred (j := n) (cochainNat_prev n)))).symm

/-- The total augmentation is a quasi-isomorphism whenever all
augmented horizontal rows are exact and their augmentations are
injective. -/
theorem total_augmentation_quasiIso
    (ha : ∀ n, Function.Injective (linearMap (a n)))
    (hzero : ∀ q, Function.Exact (linearMap (a q)) (linearMap ((K.d 0 1).f q)))
    (hExact : ∀ p q, Function.Exact (linearMap ((K.d p (p + 1)).f q))
      (linearMap ((K.d (p + 1) (p + 2)).f q))) :
    QuasiIso f := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  let H := homologyMap f n
  let C₀ := cyclesMap f n
  let i₀ := linearMap (E.iCycles n)
  let i₁ := linearMap ((Tot).iCycles n)
  let π₀ := linearMap (E.homologyπ n)
  let π₁ := linearMap ((Tot).homologyπ n)
  have hC (v : (E.cycles n).V) : i₁ (linearMap C₀ v) = e n (i₀ v) := by
    simpa only [linearMap_comp, LinearMap.comp_apply] using
      LinearMap.congr_fun (congrArg linearMap (cyclesMap_i f n)) v
  have hπ (v : (E.cycles n).V) : linearMap H (π₀ v) = π₁ (linearMap C₀ v) := by
    simpa only [linearMap_comp, LinearMap.comp_apply] using
      LinearMap.congr_fun (congrArg linearMap (homologyπ_naturality f n)) v
  have hd₀ (u : (E.X n.pred).V) :
      i₀ (linearMap (E.toCycles n.pred n) u) = linearMap (E.d n.pred n) u := by
    simpa only [linearMap_comp, LinearMap.comp_apply] using
      LinearMap.congr_fun (congrArg linearMap (E.toCycles_i n.pred n)) u
  have hd₁ (u : V n.pred) :
      i₁ (linearMap ((Tot).toCycles n.pred n) u) = linearMap ((Tot).d n.pred n) u := by
    simpa only [linearMap_comp, LinearMap.comp_apply] using
      LinearMap.congr_fun (congrArg linearMap ((Tot).toCycles_i n.pred n)) u
  have hi : Function.Injective (linearMap H) := by
    apply LinearMap.ker_eq_bot.mp
    apply le_antisymm _ bot_le
    intro x hx
    obtain ⟨v, rfl⟩ := surjective_of_epi (E.homologyπ n) x
    have hz : π₁ (linearMap C₀ v) = 0 :=
      (hπ v).symm.trans (LinearMap.mem_ker.mp hx)
    have hker : linearMap C₀ v ∈ LinearMap.range (linearMap ((Tot).toCycles n.pred n)) := by
      rw [← ker_cochain_homologyπ (K.total s) n]
      exact LinearMap.mem_ker.mpr hz
    obtain ⟨w, hw⟩ := hker
    have he : linearMap ((Tot).d n.pred n) w = e n (i₀ v) := by
      rw [← hd₁, hw, hC]
    obtain ⟨u, hu⟩ := (augmentation_reflects_boundary K) f a hf ha hzero hExact n (i₀ v) w he
    have h' : linearMap (E.toCycles n.pred n) u = v :=
      injective_of_mono (E.iCycles n) ((hd₀ u).trans hu)
    change π₀ v = 0
    rw [← h']
    change linearMap (E.toCycles n.pred n ≫ E.homologyπ n) u = 0
    rw [E.toCycles_comp_homologyπ, linearMap_zero, LinearMap.zero_apply]
  have hs : Function.Surjective (linearMap H) := by
    intro y
    obtain ⟨z, rfl⟩ := surjective_of_epi ((Tot).homologyπ n) y
    have hz : D n (i₁ z) = 0 := by
      change D n (linearMap ((Tot).iCycles n) z) = 0
      rw [← LinearMap.comp_apply, ← linearMap_comp, (Tot).iCycles_d, linearMap_zero,
        LinearMap.zero_apply]
    obtain ⟨v, w, hv, hw⟩ := (total_cycle_lift K) f a hf ha hzero hExact n (i₁ z) hz
    have hvr : v ∈ LinearMap.range i₀ := by
      rw [range_cochain_iCycles]
      exact LinearMap.mem_ker.mpr hv
    obtain ⟨x, hx⟩ := hvr
    refine ⟨π₀ x, ?_⟩
    have he : z - linearMap C₀ x = linearMap ((Tot).toCycles n.pred n) w := by
      apply injective_of_mono ((Tot).iCycles n)
      rw [map_sub, hC, hx, hd₁]
      calc
        i₁ z - e n v = i₁ z - (i₁ z - linearMap ((Tot).d n.pred n) w) := by rw [hw]
        _ = linearMap ((Tot).d n.pred n) w := by abel
    have hπzero : π₁ (z - linearMap C₀ x) = 0 := by
      rw [he]
      change linearMap ((Tot).homologyπ n) (linearMap ((Tot).toCycles n.pred n) w) = 0
      rw [← LinearMap.comp_apply, ← linearMap_comp, (Tot).toCycles_comp_homologyπ,
        linearMap_zero, LinearMap.zero_apply]
    rw [map_sub, sub_eq_zero] at hπzero
    exact (hπ x).trans hπzero.symm
  letI : Mono H := mono_of_injective H hi
  letI : Epi H := epi_of_surjective H hs
  exact isIso_of_mono_of_epi H

end Augmentation

/-- Horizontal exactness of a first-quadrant double complex implies
vanishing of its total cohomology. -/
theorem total_acyclic_of_horizontalExact
    (hzero : ∀ q, Function.Injective (linearMap ((K.d 0 1).f q)))
    (hex : ∀ p q, Function.Exact (linearMap ((K.d p (p + 1)).f q))
      (linearMap ((K.d (p + 1) (p + 2)).f q))) :
    (K.total s).Acyclic := by
  let E : CochainComplex C ℕ := 0
  let f : E ⟶ K.total s := 0
  let a (q : ℕ) : E.X q ⟶ (K.X 0).X q := 0
  have hE (q : ℕ) : IsZero (E.X q) :=
    (HomologicalComplex.eval _ _ q).map_isZero (isZero_zero _)
  have hι (q : ℕ) : Function.Injective (linearMap (a q)) := by
    letI : Mono (a q) := (hE q).mono _
    exact injective_of_mono _
  have hrow (q : ℕ) : Function.Exact (linearMap (a q)) (linearMap ((K.d 0 1).f q)) := by
    apply LinearMap.exact_iff.mpr
    rw [LinearMap.ker_eq_bot.mpr (hzero q)]
    simp [a, linearMap_zero]
  have haug (q : ℕ) : f.f q = a q ≫ K.ιTotal s 0 q q (Nat.zero_add q) := by
    simp [f, a]
  letI : QuasiIso f := (total_augmentation_quasiIso K) f a haug hι hrow hex
  intro q
  rw [exactAt_iff_isZero_homology]
  exact ((homologyFunctor C s q).map_isZero (isZero_zero (CochainComplex C ℕ))).of_iso
    (asIso (homologyMap f q)).symm

/-- In a degreewise short exact sequence, a horizontal quasi-isomorphism
on the quotient map induces a quasi-isomorphism on total complexes. -/
theorem total_quotient_quasiIso_of_horizontal
    (S : ShortComplex (HomologicalComplex₂ C s s))
    (hS : ∀ p q, ((S.map (HomologicalComplex.eval _ _ p)).map
      (HomologicalComplex.eval _ _ q)).ShortExact)
    (hrow : ∀ q, QuasiIso (((HomologicalComplex.eval C s q).mapHomologicalComplex s).map S.g)) :
    QuasiIso (HomologicalComplex₂.total.map S.g s) := by
  let T := S.map (HomologicalComplex₂.totalFunctor C s s s)
  have hT := total_shortExact_of_bidegrees S hS
  have hRows (q : ℕ) :
      (((HomologicalComplex.eval C s q).mapHomologicalComplex s).obj S.X₁).Acyclic := by
    let A := S.map ((HomologicalComplex.eval C s q).mapHomologicalComplex s)
    have hA : A.ShortExact :=
      HomologicalComplex.shortExact_of_degreewise_shortExact A (fun p ↦ hS p q)
    exact hA.acyclic_X₁ (hrow q)
  have hzero (q : ℕ) : Function.Injective (linearMap ((S.X₁.d 0 1).f q)) := by
    let A := ((HomologicalComplex.eval C s q).mapHomologicalComplex s).obj S.X₁
    have he := (A.exactAt_iff' (i := 0) (j := 0) (k := 1)
      (cochainNat_prev 0) ((s).next_eq' rfl)).mp (hRows q 0)
    have h₀ : A.d 0 0 = 0 := A.shape 0 0 (by decide)
    letI : Mono (A.d 0 1) := he.mono_g h₀
    exact injective_of_mono (A.d 0 1)
  have hex (p q : ℕ) : Function.Exact (linearMap ((S.X₁.d p (p + 1)).f q))
      (linearMap ((S.X₁.d (p + 1) (p + 2)).f q)) := by
    let A := ((HomologicalComplex.eval C s q).mapHomologicalComplex s).obj S.X₁
    have he := (A.exactAt_iff' (i := p) (j := p + 1) (k := p + 2)
      (cochainNat_prev (p + 1)) ((s).next_eq' rfl)).mp (hRows q (p + 1))
    exact LinearMap.exact_iff.mpr ((shortComplex_exact_iff_range _).mp he).symm
  have hK : T.X₁.Acyclic := total_acyclic_of_horizontalExact S.X₁ hzero hex
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  change IsIso (homologyMap T.g n)
  have h₀ (p : ℕ) : IsZero (T.X₁.homology p) := (exactAt_iff_isZero_homology _ _).mp (hK p)
  letI : Mono (homologyMap T.g n) := (hT.homology_exact₂ n).mono_g ((h₀ n).eq_of_src _ _)
  letI : Epi (homologyMap T.g n) :=
    (hT.homology_exact₃ n (n + 1) (show (s).Rel n (n + 1) from rfl)).epi_f ((h₀ (n + 1)).eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

end ClassicalFPP.Representations
