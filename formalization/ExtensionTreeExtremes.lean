import ExtensionTreeKernel

/-! Zero and full balance from the actual rooted ancestor relation, for both
ordinary path weights and reference-averaged weights. -/
namespace TreeInference.Addressed.Extremes
open Finset
noncomputable section

def equalSplit (s : Finset Address) (p : Address→ℝ) (x y : Address) : Prop :=
  match branches s x y with
  | none => False
  | some (u,v) => branchMass u p=branchMass v p

private theorem comparability (x y : Address) :
    splitPaths x y=none ↔ x <+: y ∨ y <+: x := by
  constructor
  · intro h; simpa [h] using splitPaths_spec x y
  · intro h
    cases hs : splitPaths x y with
    | none => rfl
    | some b =>
      obtain ⟨a,b⟩ := b
      have spec : SplitSpec x y a b := by simpa [hs] using splitPaths_spec x y
      rcases h with h|h
      · exact (spec.exclusive y (spec.leftPrefix.trans h) spec.rightPrefix).elim
      · exact (spec.exclusive x spec.leftPrefix (spec.rightPrefix.trans h)).elim

theorem local_criteria (s : Finset Address) (p : Address→ℝ) (hp : ∀i∈s,0<p i)
    (x y : Address) (hx : x∈s) (hy : y∈s) :
    let b := branchPairBalance p (branches s x y)
    (0≤b ∧ b≤1) ∧ (b=0 ↔ x <+: y ∨ y <+: x) ∧ (b=1 ↔ equalSplit s p x y) := by
  have valid := branches_valid s x y
  unfold equalSplit
  cases h : branches s x y with
  | none =>
    have hc : splitPaths x y=none := by simpa [branches,hx,hy] using h
    simp [branchPairBalance,(comparability _ _).mp hc]
  | some b =>
    obtain ⟨a,b⟩ := b
    rw [h] at valid
    obtain ⟨ha,hb,_,hxa,hyb⟩ := valid
    have hpos (u : Finset Address) (hu : u⊆s) (i : Address) (hi : i∈u) : 0<branchMass u p :=
      sum_pos' (fun j hj => (hp j (hu hj)).le) ⟨i,hi,hp i (hu hi)⟩
    have hA := hpos _ ha _ hxa
    have hB := hpos _ hb _ hyb
    have hsum : 0<branchMass a p+branchMass b p := add_pos hA hB
    have hden : 0<(branchMass a p+branchMass b p)^2 := sq_pos_of_pos hsum
    have hc : ¬(x <+: y ∨ y <+: x) := by
      intro hc
      rw [branches,if_pos ⟨hx,hy⟩,(comparability _ _).mpr hc] at h
      contradiction
    dsimp only [branchPairBalance,splitBalance]
    refine ⟨⟨by positivity,(div_le_one hden).mpr (by nlinarith [sq_nonneg (branchMass a p-branchMass b p)])⟩,
      ⟨fun h => False.elim ((ne_of_gt (div_pos (by positivity) hden)) h),fun h => (hc h).elim⟩,?_⟩
    rw [div_eq_one_iff_eq hden.ne']
    constructor
    · intro h; nlinarith [sq_nonneg (branchMass a p-branchMass b p),sq_eq_zero_iff.mp (show (branchMass a p-branchMass b p)^2=0 by nlinarith)]
    · intro h;rw [h];ring

def pairSum (s : Finset Address) (w b : Address→Address→ℝ) :=
  ∑ a∈s ×ˢ s,w a.1 a.2*b a.1 a.2

def onTop (s : Finset Address) (w : Address→Address→ℝ) :=
  ∀i∈s,∀j∈s, if i=j then w i j=0 else 0<w i j

private theorem weighted_zero (s : Finset Address) (w b : Address→Address→ℝ)
    (hw : onTop s w) (hb : ∀i∈s,∀j∈s,0≤b i j) :
    pairSum s w b=0 ↔ ∀i∈s,∀j∈s,i≠j → b i j=0 := by
  have wn (i j) (hi : i∈s) (hj : j∈s) : 0≤w i j := by
    have h := hw i hi j hj
    split at h
    · exact h.ge
    · exact h.le
  unfold pairSum
  rw [sum_eq_zero_iff_of_nonneg (fun a ha => mul_nonneg (wn _ _ (mem_product.mp ha).1 (mem_product.mp ha).2)
    (hb _ (mem_product.mp ha).1 _ (mem_product.mp ha).2))]
  constructor
  · intro H i hi j hj hn
    have pos : 0<w i j := by simpa [hn] using hw i hi j hj
    exact (mul_eq_zero.mp (H (i,j) (mem_product.mpr ⟨hi,hj⟩))).resolve_left pos.ne'
  · rintro H ⟨i,j⟩ ha
    obtain ⟨hi,hj⟩ := mem_product.mp ha
    by_cases eq : i=j
    · subst j;simp [show w i i=0 by simpa using hw i hi i hj]
    · simp [H i hi j hj eq]

def distinctPoints (s : Finset Address) := ∃i∈s,∃j∈s,i≠j

theorem pair_extremes (s : Finset Address) (p : Address→ℝ) (hp : ∀i∈s,0<p i)
    (w : Address→Address→ℝ) (hw : onTop s w) :
    let S := pairSum s w (fun i j => branchPairBalance p (branches s i j)) / pairSum s w (fun _ _ => 1)
    (S=0 ↔ ∀i∈s,∀j∈s,i <+: j ∨ j <+: i) ∧
    (S=1 ↔ distinctPoints s ∧ ∀i∈s,∀j∈s,i≠j → equalSplit s p i j) := by
  let b := fun i j => branchPairBalance p (branches s i j)
  let one := fun (_ _ : Address) => (1:ℝ)
  change (pairSum s w b/pairSum s w one=0 ↔ _) ∧ (pairSum s w b/pairSum s w one=1 ↔ _)
  have loc := local_criteria s p hp
  have hb (i) (hi : i∈s) (j) (hj : j∈s) : 0≤b i j := (loc i j hi hj).1.1
  have baseline := weighted_zero s w one hw (fun _ _ _ _ => zero_le_one)
  have diff : pairSum s w (fun i j => 1-b i j) = pairSum s w one - pairSum s w b := by
    simp [pairSum,mul_sub,sum_sub_distrib,one]
  have zeros := weighted_zero s w b hw hb
  have ones := weighted_zero s w (fun i j => 1-b i j) hw (fun i hi j hj => sub_nonneg.mpr (loc i j hi hj).1.2)
  by_cases hd : distinctPoints s
  · obtain ⟨i,hi,j,hj,hne⟩ := hd
    have hden : pairSum s w one≠0 := fun h => one_ne_zero (baseline.mp h i hi j hj hne)
    have hdist : distinctPoints s := ⟨i,hi,j,hj,hne⟩
    simp only [div_eq_zero_iff, hden,or_false,div_eq_one_iff_eq hden,hdist,true_and]
    constructor
    · rw [zeros]
      constructor
      · intro H i hi j hj
        by_cases h : i=j
        · subst j;exact Or.inl (List.prefix_refl i)
        · exact (loc i j hi hj).2.1.mp (H i hi j hj h)
      · intro H i hi j hj _;exact (loc i j hi hj).2.1.mpr (H i hi j hj)
    · rw [←sub_eq_zero,←neg_eq_zero,neg_sub,←diff,ones]
      constructor
      · intro H i hi j hj h
        exact (loc i j hi hj).2.2.mp (sub_eq_zero.mp (H i hi j hj h)).symm
      · intro H i hi j hj h
        exact sub_eq_zero.mpr ((loc i j hi hj).2.2.mpr (H i hi j hj h)).symm
  · have hden : pairSum s w one=0 := baseline.mpr (fun i hi j hj hn => (hd ⟨i,hi,j,hj,hn⟩).elim)
    simp only [hden,div_zero,zero_ne_one,hd,false_and,iff_false,not_false_eq_true,and_true,true_iff]
    intro i hi j hj
    have h : i=j := Classical.byContradiction (fun hn => hd ⟨i,hi,j,hj,hn⟩)
    subst j;exact Or.inl (List.prefix_refl i)

def averagedWeight (s : Finset Address) (p : Address→ℝ) (m : MetricSpace Address) (i j : Address) :=
  ∑k∈s, p i*p j*p k*kernelAt m i j k

theorem averaged_onTop (s : Finset Address) (p : Address→ℝ) (hp : ∀i∈s,0<p i) (m : MetricSpace Address) :
    onTop s (averagedWeight s p m) := by
  letI := m
  intro i hi j hj
  split
  · rename_i h
    subst j;simp [averagedWeight,kernelAt,referenceDistance]
  · rename_i h
    have d : 0<dist i j := dist_pos.mpr h
    have kpos (k : Address) : 0<kernelAt m i j k := by
      change 0<2*dist i j/(dist i j+dist j k+dist k i)
      positivity
    have pos (k) (hk : k∈s) := mul_pos (mul_pos (mul_pos (hp i hi) (hp j hj)) (hp k hk)) (kpos k)
    exact sum_pos' (fun k hk => (pos k hk).le) ⟨i,hi,pos i hi⟩

private theorem weighted_mean (s : Finset Address) (p : Address→ℝ) (m : MetricSpace Address)
    (b : Address→Address→ℝ) :
    tripleMean s p (fun i j k => kernelAt m i j k*b i j) =
      pairSum s (averagedWeight s p m) b := by
  simp only [pairSum,sum_product,averagedWeight,sum_mul,tripleMean_as_sums,mul_assoc]

theorem score_extremes (s : Finset Address) (p : Address→ℝ) (hp : ∀i∈s,0<p i)
    (l : Address→ℝ) (hl : ∀ i,i≠[]→0<l i) :
    (score s l hl p=0 ↔ ∀i∈s,∀j∈s,i <+: j ∨ j <+: i) ∧
    (score s l hl p=1 ↔ distinctPoints s ∧ ∀i∈s,∀j∈s,i≠j → equalSplit s p i j) := by
  let m := metric l hl
  have base := weighted_mean s p m (fun _ _ => 1)
  simp only [mul_one] at base
  have h := pair_extremes s p hp _ (averaged_onTop s p hp m)
  simpa only [score,stableScore,←weighted_mean,←base] using h

/-- The ordinary pair-distance score admits the same geometric criteria. -/
def rawScore (s : Finset Address) (p l : Address→ℝ) :=
  let w := fun i j => p i*p j*treePathLength l i j
  pairSum s w (fun i j => branchPairBalance p (branches s i j)) / pairSum s w (fun _ _ => 1)

theorem raw_extremes (s : Finset Address) (p : Address→ℝ) (hp : ∀i∈s,0<p i)
    (l : Address→ℝ) (hl : ∀ i,i≠[]→0<l i) :
    (rawScore s p l=0 ↔ ∀i∈s,∀j∈s,i <+: j ∨ j <+: i) ∧
    (rawScore s p l=1 ↔ distinctPoints s ∧ ∀i∈s,∀j∈s,i≠j → equalSplit s p i j) := by
  apply pair_extremes s p hp
  intro i hi j hj
  split
  · rename_i h;subst j;simp [treePathLength]
  · rename_i h
    letI := metric l hl
    exact mul_pos (mul_pos (hp i hi) (hp j hj)) (dist_pos.mpr h)

end
end TreeInference.Addressed.Extremes
