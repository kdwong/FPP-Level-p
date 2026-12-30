import ClassicalFPP.SectionNineDiagonal

/-! Normalization on the spherical line and comparison of the two differentials. -/
noncomputable section
namespace ClassicalFPP.SectionNine

variable {n : ℕ} {d : ℝ} {ν : Fin (n+1) → ℝ}

def deform (G : Gap ν d) (t : ℝ) (j : Fin (n+1)) : ℝ :=
  ν j + G.direction j * t

theorem deform_order (G : Gap ν d) (hν : Antitone ν) {t : ℝ} (ht : 0 ≤ t) :
    Antitone (deform G t) := by
  intro i j hij
  exact add_le_add (hν hij) (mul_le_mul_of_nonneg_right (G.grade_mono (hν hij)) ht)

theorem deform_rev (G : Gap ν d) (hw : ∀ i, ν (Fin.rev i) = -ν i) (t : ℝ) (i : Fin (n+1)) :
    deform G t (Fin.rev i) = -deform G t i := by
  have he : G.direction (Fin.rev i) = -G.direction i :=
    congrFun (G.direction_reversed Fin.revPerm hw) i
  rw [deform, deform, hw, he, neg_mul, neg_add]

/-- Simple operators on the diagonal multiplicity, with the comparison
of the derivatives of the constant section in the two induced modules. -/
structure SphericalOperators (n : ℕ) (d : ℝ) where
  simple : Fin n → ℝ → Module.End ℝ (Diagonal n)
  fixed (i : Fin n) (x : ℝ) (hx : 0 ≤ x) (v : Diagonal n)
    (hv : v.val i.castSucc = v.val i.succ) : simple i x v = v
  differential (i : Fin n) (x : ℝ) (hx : 0 ≤ x) :
    simple i x ((d+x) • coroot i) = (d-x) • coroot i
  normalized : Equiv.Perm (Fin (n+1)) → (Fin (n+1) → ℝ) → Module.End ℝ (Diagonal n)
  identity (ξ : Fin (n+1) → ℝ) (hξ : Antitone ξ) : normalized (Equiv.refl _) ξ = LinearMap.id
  compose (σ : Equiv.Perm (Fin (n+1))) (i : Fin n) (hi : σ i.succ < σ i.castSucc)
    (ξ : Fin (n+1) → ℝ) (hξ : Antitone ξ) :
    normalized σ ξ = (simple i (ξ (σ i.succ) - ξ (σ i.castSucc))).comp
      (normalized ((adjacent i).trans σ) ξ)

namespace SphericalOperators
variable (F : SphericalOperators n d) (hd : 0 < d)

include hd in
theorem simple_eq (i : Fin n) (x : ℝ) (hx : 0 ≤ x) :
    F.simple i x = RankOneTransition.operator (reflection i) d x := by
  apply RankOneTransition.eq_operator (reflection_sq i) _ _ (by linarith)
  · intro v hv
    apply F.fixed i x hx
    have h := congrFun (congrArg Subtype.val hv) i.castSucc
    change v.val (adjacent i i.castSucc) = v.val i.castSucc at h
    simpa [adjacent] using h.symm
  intro v hv
  have h := F.differential i x hx
  rw [map_smul] at h
  rw [anti_eq_coroot i v hv, map_smul, smul_comm (d+x), h, smul_comm (d-x)]

/-- Given a gap, apply the normalized operators to its associated ray. -/
def along (hd : 0 < d) (G : Gap ν d) (hν : Antitone ν) : Intertwiners G (Diagonal n) where
  diagonal := project n
  faithful := project_faithful
  R := reflection
  involutive := reflection_sq
  permutes := reflection_project
  A σ t := F.normalized σ (deform G t)
  identity t ht := F.identity _ (deform_order G hν ht)
  simple σ i hi t ht := by
    have hξ := deform_order G hν ht
    have he : deform G t (σ i.succ) - deform G t (σ i.castSucc) =
        exchangeParameter G σ i t := by unfold exchangeParameter deform; ring
    rw [F.compose σ i hi _ hξ, F.simple_eq hd _ _ (sub_nonneg.mpr (hξ hi.le)), he]

include hd in
theorem negative (hw : ∀ i, ν (Fin.rev i) = -ν i) (hν : Antitone ν)
    (i : Fin n) (hi : d < ν i.castSucc - ν i.succ)
    (g : LinearMap.BilinForm ℝ (Diagonal n))
    (hc : Continuous fun p : Diagonal n × Diagonal n ↦ g p.1 p.2)
    (hp : ∀ v, v ≠ 0 → 0 < g v v)
    (hs : ∀ ξ, Antitone ξ → (∀ j, ξ (Fin.rev j) = -ξ j) →
      ∀ v u, g (F.normalized Fin.revPerm ξ v) u = g (F.normalized Fin.revPerm ξ u) v) :
    ∃ v, g (F.normalized Fin.revPerm ν v) v < 0 := by
  obtain ⟨G⟩ := gap_of_adjacent hd.le hw hν i hi
  have he : deform G 0 = ν := by funext j; simp [deform]
  have ht := (F.along hd G hν).negative hν Fin.revPerm hw g hc hp
    (fun t ht ↦ hs _ (deform_order G hν ht) (deform_rev G hw t))
  change ∃ v, g (F.normalized Fin.revPerm (deform G 0) v) v < 0 at ht
  rwa [he] at ht

end SphericalOperators
end ClassicalFPP.SectionNine
