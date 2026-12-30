import ClassicalFPP.SectionEightCyclicRestriction
import ClassicalFPP.SectionEightSingularSupport

/-! The plane comparison for a quotient of the character-generated submodule. -/
noncomputable section
open scoped Classical TensorProduct ComplexConjugate
open CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups WithConv
namespace ClassicalFPP.SectionEight.OppositePairing
open ABPTV RationalComodule Signed PlaneOperators SectionNine
set_option autoImplicit false
set_option maxHeartbeats 1080000
set_option maxRecDepth 3400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} {R : P.Presentation}
  {M N J : HC.{0} R.pair} {γ : PairConjugation P}
  (B : OppositePairing R γ N M)
  (p : M ⟶ N) (F : CharacterCoefficient R M)
  (q : F.cyclicModule ⟶ J) (H : (inCoordinates R J).InvariantHermitianForm γ)
local notation "Y" => F.cyclicModule
local notation "i₀" => GK.linear F.cyclicInclusion.hom
local notation "f" => GK.linear q.hom
local notation "w" => F.generator
local notation "J₀" => inCoordinates R J

/-- Only the planes with positive derivative coefficient need be
present in the cyclic submodule. At a singular parameter the omitted
coordinate is in the radical of the longest intertwining product. -/
theorem comparison_on_cyclic_quotient
    {U : CompactType A} (hd : U.dim = 1)
    (b : (Fin U.dim → ℂ) ≃ₗ[ℂ] ℂ)
    (hb : ∀ k v, b (R.action U.action k v) = F.character k * b v)
    (hs : ∀ v u, (∀ k, F.value (M.obj.compactAction k v) =
      F.value (M.obj.compactAction k u)) → v = u)
    (hJ : Simple J) (hH : H.toForm.Nondegenerate)
    (hq : (f) w ≠ 0)
    {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [T2Space K]
    [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    (κ : K →* WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ))
    (hκ : SeparatingPointFamily fun k ↦ (κ k).ofConv)
    (hc : ∀ z, Continuous fun k ↦ (κ k).ofConv z)
    (hr : ∀ k, γ.coordinate.point (κ k) = κ k)
    {n : ℕ} {x : Fin (n+1) → ℝ} {δ : ℕ} {t ε r s : ℝ}
    (hx : Antitone x) (hn : ∀ j, 0 ≤ x j) (ht : |t| ≤ 1/2) (hε : ε*t = -|t|)
    (hu : 0 < (B.form (GK.linear p.hom F.vector) F.vector).re)
    {τ : CompactType A}
    {V : Fin (n+1) → (R.action τ.action).IntertwiningMap M.obj.compactAction}
    {Z : Fin (n+1) → (R.action τ.action).IntertwiningMap N.obj.compactAction}
    (h : AreaFactorization x (1/2 + δ + ε*t) r V (longest n) N p Z)
    (hV : ∀ i, 0 < planeCoefficients (1/2 + δ + ε*t) x i →
      ∀ v, V i v ∈ cyclicSpace M.obj.lieAction F.vector)
    (hpos : 0 < s)
    (orth : ∀ i j, (∑ k : Fin τ.dim,
      (B.form (Z i (Pi.single k 1)) (V j (Pi.single k 1))).re) = if i = j then s else 0) :
    Nonempty (PlaneComparison R γ J U τ x δ t ε) := by
  have h₀ : 0 ≤ 1/2 + (δ:ℝ) + ε*t := by linarith [Nat.cast_nonneg (α := ℝ) δ]
  obtain ⟨he,D,hD⟩ := B.on_cyclic_quotient p F q H hd b hb hs hJ hH hq κ hκ hc hr
  let z := omitSingularPlane (1/2 + δ + ε*t) x
  have hmem (y : Fin (n+1) → ℝ) (v : Fin τ.dim → ℂ) :
      areaMap V (z y) v ∈ cyclicSpace M.obj.lieAction F.vector := by
    rw [areaMap_apply]
    apply Submodule.sum_mem
    intro i _
    by_cases hi : z y i = 0
    · rw [hi,Complex.ofReal_zero,zero_smul]
      exact Submodule.zero_mem _
    exact Submodule.smul_mem _ _ (hV i (coefficient_pos_of_retained h₀ hn (y := y) i hi) v)
  let T := fun y ↦ F.intoCyclic (areaMap V (z y)) (hmem y)
  refine ⟨⟨Y,q,D,⟨_,he⟩,?_,canonical n h₀ 0,canonical_end h₀ 0,T,s,hpos,?_⟩⟩
  · rw [hD,F.inclusion_generator]
    exact hu
  intro y
  rw [← longest_compression h₀ hx hn r y y]
  refine Eq.trans ?_ (area_trace B.form V Z (fun k : Fin τ.dim ↦ Pi.single k 1)
    orth (product h₀ r (longest n) x (z y)) (z y))
  apply Finset.sum_congr rfl
  intro k _
  have hi : (i₀) (T y (Pi.single k 1)) = areaMap V (z y) (Pi.single k 1) := rfl
  exact (hD (T y (Pi.single k 1))).trans (by rw [hi,h.apply h₀ hx hn])

end ClassicalFPP.SectionEight.OppositePairing
