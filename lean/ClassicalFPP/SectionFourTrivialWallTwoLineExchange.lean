import ClassicalFPP.SectionFourTrivialWallTwoLineSpectrum
import ClassicalFPP.SectionFourTwoLineFamily
import ClassicalFPP.SectionFourTwoLineParity

/-! The normalized complementary exchange on the actual two-line block. -/

noncomputable section

open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule
open scoped ContDiff Manifold Topology Matrix Matrix.Norms.Operator SpecialOrthogonalCayley

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing
attribute [local instance] lemma47_matrixDiagonal_nilpotent

local notation "K₂" => typeAGeneralLinearOrthogonalSubgroup (Fin 2)
local notation "C₂" => (typeAUpperTriangularSubgroup (Fin 2)).comap (K₂).subtype
local notation "O₂" => LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so (Fin 2) ℝ)
local notation "I_K" => 𝓘(ℝ, ↥O₂)
local notation "rot" => twoLineCompactRotation
local notation "q" => rot (Real.pi / 2)
local notation "hq" => twoLineQuarter_normalizes_intersection

private local instance : ChartedSpace ↥O₂ K₂ := typeAOrthogonalChartedSpace (0 : Fin 2)
private local instance (W : Type*) [AddCommGroup W] [Module ℂ W] : Module ℝ W :=
  Module.restrictScalars ℝ ℂ W
private local instance (W : Type*) [AddCommGroup W] [Module ℂ W] : IsScalarTower ℝ ℂ W :=
  IsScalarTower.restrictScalars ℝ ℂ W

/-- In the ordered odd coefficients the normalized operator exchanges the
two original line characters. The signs are fixed by the inverse quarter-turn. -/
theorem twoLineOddExchange_apply {V : Type*} [AddCommGroup V] [Module ℂ V]
    (a : ℕ) (τ : Representation ℂ K₂ V)
    (φ : Representation.IntertwiningMap (τ.comp (C₂).subtype)
      ((twoLineOddCoefficient a).comp (C₂).subtype)) (v : V) :
    coefficientReflection C₂ τ (twoLineOddCoefficient a) q hq φ v =
      ![-φ (τ q v) 1, φ (τ q v) 0] := by
  rw [coefficientReflection_apply, twoLineOddCoefficient_quarterInverse]

/-- The quarter-turn identifies the individual ordered odd multiplicities.
The normalization uses the positive second coordinate of the inverse quarter-turn. -/
def twoLineOddExchange_ordered {V : Type*} [AddCommGroup V] [Module ℂ V]
    (a : ℕ) (τ : Representation ℂ K₂ V) :
    Representation.IntertwiningMap (τ.comp (C₂).subtype)
      (twoLineDiagonalCoefficient (a + 1) a) ≃ₗ[ℂ]
    Representation.IntertwiningMap (τ.comp (C₂).subtype)
      (twoLineDiagonalCoefficient a (a + 1)) := by
  let δ₀ := twoLineDiagonalCoefficient (a + 1) a
  let δ₁ := twoLineDiagonalCoefficient a (a + 1)
  let e := twoLineOddCoefficient_restrict a
  let T := coefficientReflection C₂ τ (twoLineOddCoefficient a) q hq
  let forward (φ : Representation.IntertwiningMap (τ.comp (C₂).subtype) δ₀) :=
    (Representation.IntertwiningMap.snd ℂ δ₀ δ₁).comp
      (e.toIntertwiningMap.comp (T (e.symm.toIntertwiningMap.comp
        ((Representation.IntertwiningMap.inl ℂ δ₀ δ₁).comp φ))))
  let backward (ψ : Representation.IntertwiningMap (τ.comp (C₂).subtype) δ₁) :=
    (Representation.IntertwiningMap.fst ℂ δ₀ δ₁).comp
      (e.toIntertwiningMap.comp (T (e.symm.toIntertwiningMap.comp
        ((Representation.IntertwiningMap.inr ℂ δ₀ δ₁).comp ψ))))
  have hf (φ : Representation.IntertwiningMap (τ.comp (C₂).subtype) δ₀) (v : V) :
      forward φ v = φ (τ q v) := by
    change (T (e.symm.toIntertwiningMap.comp
      ((Representation.IntertwiningMap.inl ℂ δ₀ δ₁).comp φ)) v) 1 = _
    rw [twoLineOddExchange_apply]
    rfl
  have hb (ψ : Representation.IntertwiningMap (τ.comp (C₂).subtype) δ₁) (v : V) :
      backward ψ v = -ψ (τ q v) := by
    change (T (e.symm.toIntertwiningMap.comp
      ((Representation.IntertwiningMap.inr ℂ δ₀ δ₁).comp ψ)) v) 0 = _
    rw [twoLineOddExchange_apply]
    rfl
  have hq₂ : q * q ∈ C₂ :=
    rotation_quarter_square_mem C₂ rot twoLineCompactRotation_geometry.2.2.1
      twoLineCompactIntersection_halfTurn_mem
  have hturn : q * q = rot Real.pi := by
    rw [← twoLineCompactRotation_geometry.2.2.1]
    congr 1
    ring
  have hchar (c : C₂) (hc : (c : K₂) = rot Real.pi) (w : ℂ) :
      δ₀ c w = -w ∧ δ₁ c w = -w := by
    have h (i : Fin 2) :
        twoLineOddCoefficient a c.val ![w, w] i = -w := by
      rw [hc, twoLineOddCoefficient_halfTurn]
      fin_cases i <;> rfl
    refine ⟨?_, ?_⟩
    · dsimp only [δ₀]
      rw [twoLineDiagonalCoefficient_apply]
      simpa using
        (twoLineOddCoefficient_diagonal a c ![w, w] 0).symm.trans (h 0)
    · dsimp only [δ₁]
      rw [twoLineDiagonalCoefficient_apply]
      simpa using
        (twoLineOddCoefficient_diagonal a c ![w, w] 1).symm.trans (h 1)
  refine
    { toFun := forward
      invFun := backward
      map_add' := ?_
      map_smul' := ?_
      left_inv := ?_
      right_inv := ?_ }
  · intro φ ψ
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro v
    change forward (φ + ψ) v = forward φ v + forward ψ v
    rw [hf, hf, hf]
    rfl
  · intro z φ
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro v
    change forward (z • φ) v = z • forward φ v
    simp only [hf, Representation.IntertwiningMap.smul_apply]
  · intro φ
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro v
    change backward (forward φ) v = φ v
    rw [hb, hf, ← Module.End.mul_apply, ← map_mul]
    have he := φ.isIntertwining (τ.comp (C₂).subtype) δ₀ ⟨q * q, hq₂⟩ v
    change φ (τ (q * q) v) = δ₀ ⟨q * q, hq₂⟩ (φ v) at he
    rw [he, (hchar _ hturn _).1, neg_neg]
  · intro ψ
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro v
    change forward (backward ψ) v = ψ v
    rw [hf, hb, ← Module.End.mul_apply, ← map_mul]
    have he := ψ.isIntertwining (τ.comp (C₂).subtype) δ₁ ⟨q * q, hq₂⟩ v
    change ψ (τ (q * q) v) = δ₁ ⟨q * q, hq₂⟩ (ψ v) at he
    rw [he, (hchar _ hturn _).2, neg_neg]

/-- The positive normalized integral determines the ordinary value on
the compact multiplicity space. The meromorphic germ is determined at
every complex parameter. -/
theorem twoLineNormalizedExchange_agrees
    {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
    [IsScalarTower ℝ ℂ W] [CompleteSpace W]
    (τ : Representation ℂ K₂ V) (δ : Representation ℂ K₂ W) (ε : ℝ)
    (T A : ℂ → Module.End ℂ
      (Representation.IntertwiningMap (τ.comp (C₂).subtype) (δ.comp (C₂).subtype)))
    (hT : IsNormalizedRankOneMultiplicityFamily C₂ rot τ δ ε T)
    (hA : IsNormalizedRankOneMultiplicityFamily C₂ rot τ δ ε A) :
    (∀ (s : ℝ), 0 < s → T (s : ℂ) = A (s : ℂ)) ∧
    ∀ φ v z, (fun w ↦ T w φ v) =ᶠ[𝓝[≠] z] (fun w ↦ A w φ v) := by
  refine ⟨?_, normalizedCoefficientFamily_eventuallyEq C₂ rot τ δ ε T A hT hA⟩
  intro s hs
  apply LinearMap.ext
  intro φ
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro v
  exact (hT.2 s hs φ v).trans (hA.2 s hs φ v).symm

/-- The normalized Knapp--Stein families in the common two-line coefficient
realizations take the calculated regular values. For equal parity the
statement applies in either direction of the exchange, including at zero.
For unequal parity the ordered map is obtained by taking the off-diagonal
component in the direct sum of the two orders. -/
theorem twoLineNormalizedExchange_regular
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (τ : Representation ℂ K₂ V) (a : ℕ) (z : ℂ)
    (hp : 1 + z ≠ 0) (hm : 1 - z ≠ 0) :
    let δ₀ := twoLineEvenCoefficient a
    let δ₁ := twoLineOddCoefficient a
    let A := evenCoefficientFamily C₂ τ δ₀ q hq
    let B := coefficientReflection C₂ τ δ₁ q hq
    ∀ (T₀ : ℂ → Module.End ℂ
        (Representation.IntertwiningMap (τ.comp (C₂).subtype) (δ₀.comp (C₂).subtype)))
      (T₁ : ℂ → Module.End ℂ
        (Representation.IntertwiningMap (τ.comp (C₂).subtype) (δ₁.comp (C₂).subtype))),
      IsNormalizedRankOneMultiplicityFamily C₂ rot τ δ₀ 0 A →
      IsNormalizedRankOneMultiplicityFamily C₂ rot τ δ₁ 1 (fun _ ↦ B) →
      IsNormalizedRankOneMultiplicityFamily C₂ rot τ δ₀ 0 T₀ →
      IsNormalizedRankOneMultiplicityFamily C₂ rot τ δ₁ 1 T₁ →
      (∀ φ v, MeromorphicNFAt (fun w ↦ T₀ w φ v) z) →
      (∀ φ v, MeromorphicNFAt (fun w ↦ T₁ w φ v) z) →
      ((∀ φ v, AnalyticAt ℂ (fun w ↦ T₀ w φ v) z) ∧ T₀ z = A z ∧
        Function.Bijective (T₀ z)) ∧
      ((∀ φ v, AnalyticAt ℂ (fun w ↦ T₁ w φ v) z) ∧ T₁ z = B ∧
        Function.Bijective (T₁ z)) := by
  intro δ₀ δ₁ A B T₀ T₁ hA hB hT₀ hT₁ hn₀ hn₁
  obtain ⟨ha, hbij₀⟩ := twoLine_even_regular_and_bijective τ δ₀ z hp hm
  obtain ⟨hb, hbij₁⟩ := twoLine_odd_regular_and_bijective τ δ₁ z
  obtain ⟨h₀, he₀⟩ := normalizedCoefficientFamily_analytic_eq C₂ rot τ δ₀ 0
    T₀ A hT₀ hA z hn₀ ha
  obtain ⟨h₁, he₁⟩ := normalizedCoefficientFamily_analytic_eq C₂ rot τ δ₁ 1
    T₁ (fun _ ↦ B) hT₁ hB z hn₁ hb
  exact ⟨⟨h₀, he₀, he₀.symm ▸ hbij₀⟩, ⟨h₁, he₁, he₁.symm ▸ hbij₁⟩⟩

section ActualBlock

variable {r : ℕ} {B L : Type} [Fintype B] [DecidableEq B] [Fintype L] [DecidableEq L]
local notation "Idx" => Fin (r + 1)
local notation "A₀" => compactSymplecticCoordinateAlgebra (r + 1)
local notation "H₀" => matrixDiagonalLie (r + 1)
local notation "Q" β => (matrixRowWeight (r + 1) (fun i ↦ ((β i : ℤ) : ℂ)) : H₀ → ℂ)

private local instance (k : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin k) ℝ) := isKilling_sp
private local instance (τ : CompactType A₀) : LieRingModule (Matrix Idx Idx ℂ) (Fin τ.dim → ℂ) :=
  LieRingModule.compLieHom _ (originalCompactMatrixAction (r + 1) τ.action)
private local instance (τ : CompactType A₀) : LieModule ℂ (Matrix Idx Idx ℂ) (Fin τ.dim → ℂ) :=
  LieModule.compLieHom _ (originalCompactMatrixAction (r + 1) τ.action)

/-- On the actual compact block constituent, a highest-weight spread of
at most two gives the rational even family and the constant odd family.
At relative parameter zero and at every real relative parameter above one
both families are regular and bijective on their respective multiplicities. -/
theorem twoLineBlockConstituent_normalized_exchange
    (f : Fin 2 ⊕ L ≃ Idx) (label : Idx → B)
    (hlabel : label (f (.inl 0)) = label (f (.inl 1)))
    (τ : CompactType A₀) (ord : Idx → ℕ)
    (hord : ∀ i j, label i = label j → ord i = ord j → i = j)
    (S : Subrepresentation (matrixBlockPointRepresentation (n := r + 1) (J := B)
      («V» := (Fin τ.dim → ℂ)) label τ.action)) (hS : IsAtom S)
    (μ : Idx → ℤ) (u : Fin τ.dim → ℂ) (hu : u ∈ S.toSubmodule) (hu0 : u ≠ 0)
    (hμ : u ∈ weightSpace (Fin τ.dim → ℂ) (Q μ))
    (hupper : ∀ i j, label i = label j → ord i < ord j → ⁅Matrix.single i j (1 : ℂ), u⁆ = 0)
    (hspan : (⨆ β : Idx → ℤ, weightSpace (Fin τ.dim → ℂ) (Q β)) = ⊤)
    (hi : ∀ i, label i = label (f (.inl 0)) → ord (f (.inl 0)) ≤ ord i)
    (hj : ∀ j, label j = label (f (.inl 1)) → ord j ≤ ord (f (.inl 1)))
    (hspread : μ (f (.inl 0)) - μ (f (.inl 1)) ≤ 2) (a : ℕ) :
    let σ := twoLineBlockConstituentRepresentation f label hlabel τ.action S
    let δ₀ := twoLineEvenCoefficient a
    let δ₁ := twoLineOddCoefficient a
    let A := evenCoefficientFamily C₂ σ δ₀ q hq
    let T := coefficientReflection C₂ σ δ₁ q hq
    IsNormalizedRankOneMultiplicityFamily C₂ rot σ δ₀ 0 A ∧
    IsNormalizedRankOneMultiplicityFamily C₂ rot σ δ₁ 1 (fun _ ↦ T) ∧
    ∀ s : ℝ, s = 0 ∨ 1 < s →
      ((∀ φ v, AnalyticAt ℂ (fun z ↦ A z φ v) (s : ℂ)) ∧ Function.Bijective (A (s : ℂ))) ∧
      ((∀ φ v, AnalyticAt ℂ (fun _ : ℂ ↦ T φ v) (s : ℂ)) ∧ Function.Bijective T) := by
  intro σ δ₀ δ₁ A T
  let hσ := twoLineBlockConstituent_smooth f label hlabel τ.action S
  have hlevel (z : ℂ) (hz : (imaginaryFiniteRepresentationDifferential inferInstance σ hσ
      (rootCompactGenerator («I» := I_K) rot twoLineCompactRotation_geometry.2.1)).HasEigenvalue z) :
      ‖z‖ ≤ 2 :=
    (twoLineBlockConstituent_rotation_norm_le f label hlabel τ ord hord S hS μ u hu hu0
      hμ hupper hspan hi hj z hz).trans (by exact_mod_cast hspread)
  refine ⟨twoLine_even_normalized_family σ δ₀ inferInstance hσ hlevel
    (twoLineEvenCoefficient_rotation a), twoLine_odd_normalized_family σ δ₁ inferInstance hσ hlevel
    (twoLineOddCoefficient_circleWeights a), ?_⟩
  intro s hs
  have hp : 1 + (s : ℂ) ≠ 0 := by
    exact_mod_cast (show 1 + s ≠ 0 by rcases hs with rfl | hs <;> linarith)
  have hm : 1 - (s : ℂ) ≠ 0 := by
    exact_mod_cast (show 1 - s ≠ 0 by rcases hs with rfl | hs <;> linarith)
  exact ⟨twoLine_even_regular_and_bijective σ δ₀ (s : ℂ) hp hm,
    twoLine_odd_regular_and_bijective σ δ₁ (s : ℂ)⟩

end ActualBlock

end ClassicalFPP.SectionFour

