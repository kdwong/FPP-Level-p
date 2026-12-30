import ClassicalFPP.LieIrreduciblePullbackEquiv
import AlgebraicFPP.Symplectic.SplitLevis
import AlgebraicFPP.HCForms
import ClassicalFPP.SectionFourOriginalNoncompactRadical
import ClassicalFPP.SectionFourPlaneFiberSpectrum
import ClassicalFPP.ConnectedLieSubspaces
import ClassicalFPP.CompactTypeDescent
import ClassicalFPP.SectionFourOriginalMatrixHighest
import ClassicalFPP.SectionFourOriginalTangentIntertwiner
import LanglandsLean.RepresentationTheory.RealCoveringGroups.HighestWeightLowering

/-! The diagonal spectrum needed from the scalar holomorphic factor of
Lemma 4.7. We use nonnegative increments and even trace increments. -/

noncomputable section
open Langlands.HarishChandra
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical BigOperators TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable {I : Type*} [Fintype I] [LinearOrder I]

local notation "M" => Matrix I I ℂ
local notation "G" => LieAlgebra.Symplectic.sp I ℂ

private theorem symplectic_blocks_decompose (X : G) :
    symplecticLevi X.val.toBlocks₁₁ +
      symplecticLower (symplecticLowerBlock X) + symplecticUpper (symplecticUpperBlock X) = X := by
  have h := X.property
  change X.val ∈ skewAdjointMatricesLieSubalgebra (Matrix.J I ℂ) at h
  rw [mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule] at h
  change X.val.transpose * Matrix.J I ℂ = Matrix.J I ℂ * (-X.val) at h
  rw [← Matrix.fromBlocks_toBlocks X.val] at h
  have hs := congrArg Matrix.toBlocks₁₂ h
  simp only [Matrix.J, Matrix.fromBlocks_transpose, Matrix.fromBlocks_neg,
    Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one,
    Matrix.one_mul, Matrix.mul_neg, Matrix.neg_mul, neg_neg, neg_zero, add_zero, zero_add,
    Matrix.toBlocks_fromBlocks₁₂] at hs
  have he : X.val.toBlocks₂₂ = -X.val.toBlocks₁₁.transpose := hs.symm
  apply Subtype.ext
  change symplecticLeviMatrix X.val.toBlocks₁₁ +
    Matrix.fromBlocks 0 0 X.val.toBlocks₂₁ 0 + Matrix.fromBlocks 0 X.val.toBlocks₁₂ 0 0 = X.val
  rw [← Matrix.fromBlocks_toBlocks X.val, he]
  unfold symplecticLeviMatrix
  simp only [Matrix.toBlocks_fromBlocks₁₁, Matrix.toBlocks_fromBlocks₁₂,
    Matrix.toBlocks_fromBlocks₂₁, Matrix.fromBlocks_add]
  simp

private def holomorphicUpperLie : LieSubalgebra ℂ G :=
  { symplecticUpperSpace I with
    lie_mem' := by
      rintro X Y ⟨B, rfl⟩ ⟨C, rfl⟩
      rw [symplecticUpper_abelian]
      exact (symplecticUpperSpace I).zero_mem }

private def holomorphicOppositeLie : LieSubalgebra ℂ G :=
  { (symplecticUpperBlock (I := I)).ker with
    lie_mem' := by
      intro X Y hX hY
      have hx : X.val.toBlocks₁₂ = 0 :=
        congrArg Subtype.val (LinearMap.mem_ker.mp hX)
      have hy : Y.val.toBlocks₁₂ = 0 :=
        congrArg Subtype.val (LinearMap.mem_ker.mp hY)
      apply LinearMap.mem_ker.mpr
      apply Subtype.ext
      change (X.val * Y.val - Y.val * X.val).toBlocks₁₂ = 0
      rw [← Matrix.fromBlocks_toBlocks X.val, ← Matrix.fromBlocks_toBlocks Y.val]
      rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, hx, hy]
      ext i j
      simp [Matrix.toBlocks₁₂] }

private theorem holomorphicUpper_sup_opposite :
    (holomorphicUpperLie (I := I)).toSubmodule ⊔ holomorphicOppositeLie.toSubmodule = ⊤ := by
  apply top_unique
  intro X _
  refine Submodule.mem_sup.mpr
    ⟨symplecticUpper (symplecticUpperBlock X), ⟨_, rfl⟩,
      symplecticLevi X.val.toBlocks₁₁ + symplecticLower (symplecticLowerBlock X), ?_, ?_⟩
  · apply LinearMap.mem_ker.mpr
    apply Subtype.ext
    ext i j
    simp [symplecticUpperBlock, symplecticLevi, symplecticLeviMatrix,
      symplecticLower, Matrix.toBlocks₁₂]
  · rw [add_comm]
    exact symplectic_blocks_decompose X

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  [LieRingModule (LieAlgebra.Symplectic.sp I ℂ) V] [LieModule ℂ (LieAlgebra.Symplectic.sp I ℂ) V]

private def holomorphicWord (v : V) : List (I × I) → V
  | [] => v
  | ij :: xs => ⁅symplecticUpper (symmetricRoot ij.1 ij.2), holomorphicWord v xs⁆

private theorem holomorphicWord_span [LieModule.IsIrreducible ℂ G V]
    (A : ℤ) (v : V) (hv : v ≠ 0)
    (hlevi : ∀ B : M, ⁅symplecticLevi B, v⁆ = ((A : ℂ) * B.trace) • v)
    (hlower : ∀ B : symmetricMatrices I, ⁅symplecticLower B, v⁆ = 0) :
    Submodule.span ℂ (Set.range (holomorphicWord (I := I) v)) = ⊤ := by
  let W := Submodule.span ℂ (Set.range (holomorphicWord (I := I) v))
  let U := holomorphicUpperLie (I := I)
  have hstable (X : U) (w : V) (hw : w ∈ W) : ⁅(X : G), w⁆ ∈ W := by
    obtain ⟨B, hB⟩ := X.property
    have hroot (i j : I) : ⁅symplecticUpper (symmetricRoot i j), w⁆ ∈ W := by
      let T := LieModule.toEnd ℂ G V (symplecticUpper (symmetricRoot i j))
      have hle : W ≤ W.comap T := by
        apply Submodule.span_le.mpr
        rintro _ ⟨xs, rfl⟩
        exact Submodule.subset_span (Set.mem_range_self ((i, j) :: xs))
      exact hle hw
    change ⁅(X : G), w⁆ ∈ W
    rw [← hB, ← symmetricRoot_sum B, map_smul, map_sum]
    simp only [map_sum, map_smul, smul_lie, sum_lie]
    exact W.smul_mem _ (W.sum_mem fun i _ ↦ W.sum_mem fun j _ ↦ W.smul_mem _ (hroot i j))
  let L : LieSubmodule ℂ U V := { W with lie_mem := fun {x m} hm ↦ hstable x m hm }
  have hmem : v ∈ L := Submodule.subset_span (Set.mem_range_self [])
  have hline (Y : G) (hY : Y ∈ holomorphicOppositeLie.toSubmodule) :
      ∃ c : ℂ, ⁅Y, v⁆ = c • v := by
    have htop : symplecticUpperBlock Y = 0 := LinearMap.mem_ker.mp hY
    have he := symplectic_blocks_decompose Y
    rw [htop, map_zero, add_zero] at he
    exact ⟨_, by rw [← he, add_lie, hlower, add_zero, hlevi]⟩
  have hspan := lieSpan_eq_top_of_complementary_eigenvector U holomorphicOppositeLie
    holomorphicUpper_sup_opposite v hv hline
  have hle : LieSubmodule.lieSpan ℂ U {v} ≤ L :=
    LieSubmodule.lieSpan_le.mpr (Set.singleton_subset_iff.mpr hmem)
  apply top_unique
  intro x _
  apply hle
  change x ∈ (LieSubmodule.lieSpan ℂ U {v}).toSubmodule
  rw [hspan]
  exact Submodule.mem_top

private theorem holomorphicWord_diagonal (A : ℤ) (v : V)
    (hlevi : ∀ B : M, ⁅symplecticLevi B, v⁆ = ((A : ℂ) * B.trace) • v)
    (f : I → ℤ) (xs : List (I × I)) :
    ⁅symplecticLevi (Matrix.diagonal (fun i ↦ (f i : ℂ))), holomorphicWord v xs⁆ =
      ((A * (∑ i, f i) + (xs.map fun ij ↦ f ij.1 + f ij.2).sum : ℤ) : ℂ) •
        holomorphicWord v xs := by
  induction xs with
  | nil =>
    simpa [holomorphicWord, Matrix.trace_diagonal] using
      hlevi (Matrix.diagonal (fun i ↦ (f i : ℂ)))
  | cons ij xs ih =>
    simp only [holomorphicWord, List.map_cons, List.sum_cons, Int.cast_add, Int.cast_mul]
    rw [leibniz_lie, symplecticUpper_root_weight, smul_lie, ih]
    simp only [lie_smul, Int.cast_add, Int.cast_mul]
    rw [← add_smul]
    congr 1
    ring

private theorem holomorphicWord_trace (A : ℤ) (v : V)
    (hlevi : ∀ B : M, ⁅symplecticLevi B, v⁆ = ((A : ℂ) * B.trace) • v)
    (xs : List (I × I)) :
    ⁅symplecticLevi (Matrix.diagonal fun _ : I ↦ (1 : ℂ)), holomorphicWord v xs⁆ =
      ((A * (Fintype.card I : ℤ) + 2 * (xs.length : ℤ) : ℤ) : ℂ) • holomorphicWord v xs := by
  have hlen : (xs.map (fun _ : I × I ↦ (1 : ℤ) + 1)).sum = 2 * (xs.length : ℤ) := by
    induction xs with
    | nil => simp
    | cons ij xs ih =>
      simp only [List.map_cons, List.sum_cons, ih, List.length_cons, Nat.cast_add, Nat.cast_one]
      ring
  have he := holomorphicWord_diagonal A v hlevi (fun _ ↦ 1) xs
  rw [hlen] at he
  simpa using he

/-- In an irreducible scalar lowest-weight symplectic module, every
diagonal weight has each coordinate at least the lowest determinant
weight, and its trace differs from the lowest trace by an even
nonnegative integer. The hypothesis on the lower radical is the
holomorphic lowest-weight condition. -/
theorem holomorphic_weight_lower_and_even_trace [LieModule.IsIrreducible ℂ G V]
    (A : ℤ) (v : V) (hv : v ≠ 0)
    (hlevi : ∀ B : M, ⁅symplecticLevi B, v⁆ = ((A : ℂ) * B.trace) • v)
    (hlower : ∀ B : symmetricMatrices I, ⁅symplecticLower B, v⁆ = 0)
    (μ : I → ℤ) (w : V) (hw : w ≠ 0)
    (hdiag : ∀ f : I → ℤ,
      ⁅symplecticLevi (Matrix.diagonal (fun i ↦ (f i : ℂ))), w⁆ =
        ((∑ i, μ i * f i : ℤ) : ℂ) • w) :
    (∀ i, A ≤ μ i) ∧ ∃ d : ℕ, (∑ i, (μ i - A)) = 2 * (d : ℤ) := by
  have hsp := holomorphicWord_span A v hv hlevi hlower
  have hvalue (f : I → ℤ) :
      ∃ xs : List (I × I), (∑ i, μ i * f i) =
        A * (∑ i, f i) + (xs.map fun ij ↦ f ij.1 + f ij.2).sum := by
    obtain ⟨xs, hxs⟩ := RealPlane.spanning_eigenvalue_mem
      (LieModule.toEnd ℂ G V (symplecticLevi (Matrix.diagonal (fun i ↦ (f i : ℂ)))))
      (holomorphicWord (I := I) v)
      (fun xs ↦ ((A * (∑ i, f i) + (xs.map fun ij ↦ f ij.1 + f ij.2).sum : ℤ) : ℂ))
      (holomorphicWord_diagonal A v hlevi f) hsp _ w hw (hdiag f)
    exact ⟨xs, by exact_mod_cast hxs⟩
  constructor
  · intro i
    let f : I → ℤ := Pi.single i 1
    obtain ⟨xs, hxs⟩ := hvalue f
    have hleft : (∑ x, μ x * f x) = μ i := by
      simp [f, Pi.single_apply, mul_ite]
    have hright : (∑ x, f x) = 1 := by simp [f, Pi.single_apply]
    rw [hleft, hright, mul_one] at hxs
    have hnonneg : 0 ≤ (xs.map fun ij ↦ f ij.1 + f ij.2).sum := by
      apply List.sum_nonneg
      intro a ha
      obtain ⟨ij, _, rfl⟩ := List.mem_map.mp ha
      have hf (x : I) : 0 ≤ f x := by simp [f, Pi.single_apply, apply_ite]
      exact add_nonneg (hf ij.1) (hf ij.2)
    omega
  · have hw' :
        ⁅symplecticLevi (Matrix.diagonal fun _ : I ↦ (1 : ℂ)), w⁆ =
          ((∑ i, μ i : ℤ) : ℂ) • w := by
      simpa using hdiag (fun _ ↦ 1)
    obtain ⟨xs, hxs⟩ := RealPlane.spanning_eigenvalue_mem
      (LieModule.toEnd ℂ G V (symplecticLevi (Matrix.diagonal fun _ : I ↦ (1 : ℂ))))
      (holomorphicWord (I := I) v)
      (fun xs ↦ ((A * (Fintype.card I : ℤ) + 2 * (xs.length : ℤ) : ℤ) : ℂ))
      (holomorphicWord_trace A v hlevi) hsp _ w hw hw'
    refine ⟨xs.length, ?_⟩
    have he : (∑ i, μ i) = A * (Fintype.card I : ℤ) + 2 * (xs.length : ℤ) := by
      exact_mod_cast hxs
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, he]
    simp only [Finset.card_univ]
    ring

/-- The least central eigenspace of a scalar lowest-weight module is
exactly its determinant line. -/
theorem holomorphic_lowest_trace_space [LieModule.IsIrreducible ℂ G V]
    (A : ℤ) (v : V) (hv : v ≠ 0)
    (hlevi : ∀ B : M, ⁅symplecticLevi B, v⁆ = ((A : ℂ) * B.trace) • v)
    (hlower : ∀ B : symmetricMatrices I, ⁅symplecticLower B, v⁆ = 0) :
    (LieModule.toEnd ℂ G V (symplecticLevi (Matrix.diagonal fun _ : I ↦ (1 : ℂ)))).eigenspace
        ((A : ℂ) * (Fintype.card I : ℂ)) = Submodule.span ℂ {v} := by
  let H := LieModule.toEnd ℂ G V (symplecticLevi (Matrix.diagonal fun _ : I ↦ (1 : ℂ)))
  let ν (xs : List (I × I)) : ℂ := ((A * (Fintype.card I : ℤ) + 2 * (xs.length : ℤ) : ℤ) : ℂ)
  have hν : ν [] = (A : ℂ) * (Fintype.card I : ℂ) := by simp [ν]
  change H.eigenspace _ = _
  rw [← hν]
  apply le_antisymm
  · intro w hw
    apply RealPlane.spanning_eigenline_of_unique_index H (holomorphicWord (I := I) v) ν
      (holomorphicWord_trace A v hlevi) (holomorphicWord_span A v hv hlevi hlower) []
    · intro xs hx
      have he : A * (Fintype.card I : ℤ) + 2 * (xs.length : ℤ) =
          A * (Fintype.card I : ℤ) + 2 * (([] : List (I × I)).length : ℤ) := by
        dsimp only [ν] at hx
        exact_mod_cast hx
      apply List.length_eq_zero_iff.mp
      simp only [List.length_nil, Nat.cast_zero, mul_zero, add_zero] at he
      omega
    · exact Module.End.mem_eigenspace_iff.mp hw
  · apply Submodule.span_le.mpr
    rintro _ ⟨rfl⟩
    exact Module.End.mem_eigenspace_iff.mpr (holomorphicWord_trace A v hlevi [])

set_option maxHeartbeats 990000
set_option maxRecDepth 3600
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

section Original

variable (m : ℕ)
local notation "spR" => LieAlgebra.Symplectic.sp (Fin m) ℝ
local notation "spC" => LieAlgebra.Symplectic.sp (Fin m) ℂ
local notation "A₀" => compactSymplecticCoordinateAlgebra m
local notation "Kₐ" => ℂ ⊗[ℝ] A₀
local notation "P" => originalSymplecticCartanPair m
local notation "Φ" => (originalNativeSymplecticMatrixCoordinates m).lie

private local instance : IsKilling ℝ spR := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] spR) := isKilling_complexification

private abbrev holomorphicLieAction
    (Y : HC.{0} (splitSymplecticPresentation m).pair) : spC →ₗ⁅ℂ⁆ Module.End ℂ Y.obj.V := Y.obj.lieAction.comp (Φ).symm.toLieHom

private theorem holomorphicLieAction_apply
    (Y : HC.{0} (splitSymplecticPresentation m).pair) (X : ℂ ⊗[ℝ] spR) (x : Y.obj.V) : holomorphicLieAction m Y ((Φ) X) x = Y.obj.lieAction X x := by
  exact congrArg (fun Z ↦ Y.obj.lieAction Z x) ((Φ).symm_apply_apply X)

private theorem irreducible_pullback {A g l : Type} [CommRing A] [HopfAlgebra ℂ A]
    [LieRing g] [LieAlgebra ℂ g] [LieRing l] [LieAlgebra ℂ l]
    {R : GKCoordinates A g} [R.Presentation]
    [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ A)]
    (Y : Representations.{0} R) (hY : Y.IsIrreducible)
    (hp : RationalComodule.AlgebraicPointsSeparate A)
    (hc : ∀ e : A, e * e = e → e = 0 ∨ e = 1) (f : l ≃ₗ⁅ℂ⁆ g) :
    letI : LieRingModule l Y.V := LieRingModule.compLieHom Y.V (Y.action.comp f.toLieHom)
    letI : LieModule ℂ l Y.V := LieModule.compLieHom Y.V (Y.action.comp f.toLieHom)
    LieModule.IsIrreducible ℂ l Y.V := by
  letI : LieRingModule g Y.V := LieRingModule.compLieHom Y.V Y.action
  letI : LieModule ℂ g Y.V := LieModule.compLieHom Y.V Y.action
  letI : Nontrivial Y.V := hY.1
  letI : LieModule.IsIrreducible ℂ g Y.V := Y.lieIrreducible_of_connected hp hc hY
  exact lieIrreducible_pullback_equiv («M» := Y.V) f

private theorem holomorphicLieAction_irreducible
    (Y : HC.{0} (splitSymplecticPresentation m).pair) (hY : (ABPTV.inCoordinates (splitSymplecticPresentation m) Y).IsIrreducible) :
    letI : LieRingModule spC Y.obj.V := LieRingModule.compLieHom Y.obj.V (holomorphicLieAction m Y)
    letI : LieModule ℂ spC Y.obj.V := LieModule.compLieHom Y.obj.V (holomorphicLieAction m Y)
    LieModule.IsIrreducible ℂ spC Y.obj.V := by
  letI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ Kₐ) :=
    Module.Finite.of_injective (P).inclusion.toLinearMap (P).injective_inclusion
  exact irreducible_pullback (R := (P).pairCoordinates)
    (ABPTV.inCoordinates (splitSymplecticPresentation m) Y) hY
    (compactCoordinateAlgebraicPointsSeparate m) (compactOriginalCoordinate_connected m) (Φ).symm

private theorem holomorphicLieAction_compact
    (Y : HC.{0} (splitSymplecticPresentation m).pair) (B : Matrix (Fin m) (Fin m) ℂ) (x : Y.obj.V) :
    holomorphicLieAction m Y (symplecticLevi B) x = originalCompactMatrixAction m (ABPTV.inCoordinates (splitSymplecticPresentation m) Y).coaction B x := by
  let Z := (originalNativeCompactLieEquiv m).symm B
  have he : (Φ) Z.val = symplecticLevi B := by
    rw [originalNativeCompactLieEquiv_coordinates, LieEquiv.apply_symm_apply]
  let W := ABPTV.inCoordinates (splitSymplecticPresentation m) Y
  have hz := (congrArg (fun t ↦ holomorphicLieAction m Y t x) he.symm).trans
    (holomorphicLieAction_apply m Y Z.val x)
  have hi : (P).inclusion (originalCompactTangentEquiv m Z) = Z.val :=
    originalCompactTangentEquiv_inclusion m Z
  refine hz.trans ((congrArg (fun t ↦ Y.obj.lieAction t x) hi.symm).trans ?_)
  exact LinearMap.congr_fun (W.differential (originalCompactTangentEquiv m Z)) x

/-- The holomorphic spectrum bound in the original symplectic Cartan
pair. The lowest-weight conditions are the determinant differential on
the compact Lie algebra and annihilation by the lower noncompact
radical in the native matrix coordinates. -/
theorem original_holomorphic_weight_lower_and_even_trace

    (Y : HC.{0} (splitSymplecticPresentation m).pair) (hY : (ABPTV.inCoordinates (splitSymplecticPresentation m) Y).IsIrreducible)
    (A : ℤ) (v : Y.obj.V) (hv : v ≠ 0)
    (hlevi : ∀ B : Matrix (Fin m) (Fin m) ℂ,
      originalCompactMatrixAction m (ABPTV.inCoordinates (splitSymplecticPresentation m) Y).coaction B v = ((A : ℂ) * B.trace) • v)
    (hlower : ∀ B : symmetricMatrices (Fin m), Y.obj.lieAction ((Φ).symm (symplecticLower B)) v = 0)
    (μ : Fin m → ℤ) (w : Y.obj.V) (hw : w ≠ 0)
    (hdiag : ∀ f : Fin m → ℤ, originalCompactMatrixAction m (ABPTV.inCoordinates (splitSymplecticPresentation m) Y).coaction
      (Matrix.diagonal (fun i ↦ (f i : ℂ))) w = ((∑ i, μ i * f i : ℤ) : ℂ) • w) :
    (∀ i, A ≤ μ i) ∧ ∃ d : ℕ, (∑ i, (μ i - A)) = 2 * (d : ℤ) := by
  letI : LieRingModule spC Y.obj.V := LieRingModule.compLieHom Y.obj.V (holomorphicLieAction m Y)
  letI : LieModule ℂ spC Y.obj.V := LieModule.compLieHom Y.obj.V (holomorphicLieAction m Y)
  letI : LieModule.IsIrreducible ℂ spC Y.obj.V := holomorphicLieAction_irreducible m Y hY
  exact holomorphic_weight_lower_and_even_trace A v hv
    (fun B ↦ (holomorphicLieAction_compact m Y B v).trans (hlevi B)) hlower μ w hw
    (fun f ↦ (holomorphicLieAction_compact m Y _ w).trans (hdiag f))

/-- In the original scalar holomorphic module, the lowest trace
eigenspace is the line generated by the specified vector. -/
theorem original_holomorphic_lowest_trace_space

    (Y : HC.{0} (splitSymplecticPresentation m).pair) (hY : (ABPTV.inCoordinates (splitSymplecticPresentation m) Y).IsIrreducible) (A : ℤ) (v : Y.obj.V) (hv : v ≠ 0)
    (hlevi : ∀ B : Matrix (Fin m) (Fin m) ℂ,
      originalCompactMatrixAction m (ABPTV.inCoordinates (splitSymplecticPresentation m) Y).coaction B v = ((A : ℂ) * B.trace) • v)
    (hlower : ∀ B : symmetricMatrices (Fin m), Y.obj.lieAction ((Φ).symm (symplecticLower B)) v = 0) :
    (originalCompactMatrixAction m (ABPTV.inCoordinates (splitSymplecticPresentation m) Y).coaction (1 : Matrix (Fin m) (Fin m) ℂ)).eigenspace
      ((A : ℂ) * (m : ℂ)) = Submodule.span ℂ {v} := by
  letI : LieRingModule spC Y.obj.V := LieRingModule.compLieHom Y.obj.V (holomorphicLieAction m Y)
  letI : LieModule ℂ spC Y.obj.V := LieModule.compLieHom Y.obj.V (holomorphicLieAction m Y)
  letI : LieModule.IsIrreducible ℂ spC Y.obj.V := holomorphicLieAction_irreducible m Y hY
  have e : LieModule.toEnd ℂ spC Y.obj.V (symplecticLevi (Matrix.diagonal fun _ : Fin m ↦ (1 : ℂ))) =
      originalCompactMatrixAction m (ABPTV.inCoordinates (splitSymplecticPresentation m) Y).coaction (1 : Matrix (Fin m) (Fin m) ℂ) := by
    rw [Matrix.diagonal_one]
    exact LinearMap.ext (holomorphicLieAction_compact m Y 1)
  have h := holomorphic_lowest_trace_space A v hv
    (fun B ↦ (holomorphicLieAction_compact m Y B v).trans (hlevi B)) hlower
  rw [e, Fintype.card_fin] at h
  exact h

/-- The holomorphic condition on a product constituent in Lemma 4.7 is
satisfied by the highest weight of every compact type occurring in the
original scalar lowest-weight module. -/
theorem original_holomorphic_compact_type_lower_and_even_trace

    (Y : HC.{0} (splitSymplecticPresentation m).pair) (hY : (ABPTV.inCoordinates (splitSymplecticPresentation m) Y).IsIrreducible)
    (A : ℤ) (v : Y.obj.V) (hv : v ≠ 0)
    (hlevi : ∀ B : Matrix (Fin m) (Fin m) ℂ,
      originalCompactMatrixAction m (ABPTV.inCoordinates (splitSymplecticPresentation m) Y).coaction B v = ((A : ℂ) * B.trace) • v)
    (hlower : ∀ B : symmetricMatrices (Fin m), Y.obj.lieAction ((Φ).symm (symplecticLower B)) v = 0)
    (τ : CompactType A₀) (μ : Fin m → ℤ)
    (hτ : (originalNativeCompactWeightData m).IsHighestWeight τ
      (originalNativeCompactWeight m (fun i ↦ (μ i : ℂ))))
    (hocc : τ.Occurs (ABPTV.inCoordinates (splitSymplecticPresentation m) Y).coaction) :
    (∀ i, A ≤ μ i) ∧ ∃ d : ℕ, (∑ i, (μ i - A)) = 2 * (d : ℤ) := by
  obtain ⟨u, hu, hdiagonal, _⟩ := originalCompactMatrixAction_hasHighestWeight m τ μ hτ
  obtain ⟨F, hF⟩ := hocc
  letI := τ.action
  letI := (ABPTV.inCoordinates (splitSymplecticPresentation m) Y).coaction
  have hF0 : F u ≠ 0 := by
    intro he
    exact hu (simple_hom_injective τ.action (ABPTV.inCoordinates (splitSymplecticPresentation m) Y).coaction τ.simple.2 F hF
      (he.trans F.map_zero.symm))
  apply original_holomorphic_weight_lower_and_even_trace m Y hY A v hv hlevi hlower μ (F u) hF0
  intro f
  let B := Matrix.diagonal (fun i ↦ (f i : ℂ))
  have he := RationalComodule.differential_natural
    (originalCompactTangentEquiv m ((originalNativeCompactLieEquiv m).symm B)) F u
  change originalCompactMatrixAction m (ABPTV.inCoordinates (splitSymplecticPresentation m) Y).coaction B (F u) =
    F (originalCompactMatrixAction m τ.action B u) at he
  rw [he, hdiagonal, map_smul]
  push_cast
  rfl

end Original

end ClassicalFPP.SectionFour
