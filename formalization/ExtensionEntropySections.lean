import ExtensionInference

/-! E07-1 finite depth sections, including arbitrary positive Rényi orders.
A row can disappear altogether, or its supported branch count can drop. -/
namespace TreeInference.Sections
open Finset Filter
noncomputable section

def entropy {α} [Fintype α] (order : ℝ) (p : α→ℝ) :=
  if order=1 then ∑ i,Real.negMulLog (p i)
  else Real.log (∑ i,(p i)^order)/(1-order)

theorem entropy_tendsto {α τ} [Fintype α] {l : Filter τ} {order : ℝ} (ho : 0<order)
    (p : τ→α→ℝ) (q : α→ℝ) (hq : ∀i,0≤q i) (hn : ∑i,q i=1)
    (hc : ∀ i,Tendsto (fun t => p t i) l (nhds (q i))) :
    Tendsto (fun t => entropy order (p t)) l (nhds (entropy order q)) := by
  by_cases h : order=1
  · simp only [entropy,h,↓reduceIte]
    exact tendsto_finset_sum _ fun i _ => (Real.continuous_negMulLog.tendsto _).comp (hc i)
  · simp only [entropy,h,↓reduceIte]
    have hpos : ∃ i,0<q i := by
      by_contra! hz
      have hall (i) : q i=0 := le_antisymm (hz i) (hq i)
      simp [hall] at hn
    obtain ⟨i,hi⟩ := hpos
    have hs : 0<∑ j,(q j)^order := sum_pos' (fun j _ => Real.rpow_nonneg (hq j) _)
      ⟨i,mem_univ _,Real.rpow_pos_of_pos hi _⟩
    have hr := tendsto_finset_sum univ (fun j _ =>
      ((Real.continuous_rpow_const ho.le).tendsto (q j)).comp (hc j))
    exact ((Real.continuousAt_log hs.ne').tendsto.comp hr).div_const _

theorem entropy_nonnegative {α} [Fintype α] {order : ℝ} (ho : 0<order) (q : α→ℝ)
    (hq : ∀i,0≤q i) (hn : ∑i,q i=1) : 0≤entropy order q := by
  have h1 (i) : q i≤1 := hn ▸ single_le_sum (fun j _ => hq j) (mem_univ i)
  rcases lt_trichotomy order 1 with h|h|h
  · have hs : 1≤∑i,(q i)^order := hn ▸ sum_le_sum (fun i _ => by
      simpa using Real.rpow_le_rpow_of_exponent_ge' (hq i) (h1 i) ho.le h.le)
    simp only [entropy,h.ne,↓reduceIte]
    exact div_nonneg (Real.log_nonneg hs) (by linarith)
  · simp only [entropy,h,↓reduceIte]
    exact sum_nonneg (fun i _ => Real.negMulLog_nonneg (hq i) (h1 i))
  · have hs : ∑i,(q i)^order≤1 := hn ▸ sum_le_sum (fun i _ => by
      simpa using Real.rpow_le_rpow_of_exponent_ge' (hq i) (h1 i) zero_le_one h.le)
    simp only [entropy,h.ne',↓reduceIte]
    exact div_nonneg_of_nonpos (Real.log_nonpos (sum_nonneg (fun i _ => Real.rpow_nonneg (hq i) _)) hs)
      (by linarith)

theorem entropy_singleton {α} [Fintype α] [DecidableEq α] {order : ℝ} (ho : 0<order) (a : α) :
    entropy order (fun i => if i=a then 1 else 0)=0 := by
  by_cases h : order=1
  · simp [entropy,h,apply_ite]
  · simp [entropy,h,ite_pow,apply_ite,Real.zero_rpow ho.ne']

def evenness (n : ℕ) (H : ℝ) := if n=1 then 1 else H/Real.log n

def correction (n r : ℕ) (H : ℝ) :=
  if r=n then 0 else if r=1 then 1 else H*(1/Real.log r-1/Real.log n)

theorem evenness_difference {n r : ℕ} (hr : 0<r) (hn : r≤n) (H : ℝ)
    (hzero : r=1 → H=0) : evenness r H-evenness n H=correction n r H := by
  by_cases he : r=n
  · subst r;simp [correction]
  · have hn' : n≠1 := by omega
    by_cases hu : r=1
    · simp [evenness,correction,he,hn',Ne.symm hn',hu,hzero hu]
    · simp [evenness,correction,he,hu,hn'];ring

theorem correction_nonnegative {n r : ℕ} (hr : 0<r) (hn : r≤n) (H : ℝ) (hH : 0≤H) :
    0≤correction n r H := by
  unfold correction
  split_ifs with he hu
  · rfl
  · norm_num
  · have hr2 : (1:ℝ)<r := by exact_mod_cast (show 1<r by omega)
    have hlog : 0<Real.log r := Real.log_pos hr2
    have hle : Real.log r≤Real.log n := Real.log_le_log (by linarith) (by exact_mod_cast hn)
    exact mul_nonneg hH (sub_nonneg.mpr (one_div_le_one_div_of_le hlog hle))

/-- Already-integrated width and weight for each depth section. At a row
whose limiting weight vanishes we need no convergence of its individual
branch shares. -/
theorem deletion_limit {α I τ} [Fintype α] [DecidableEq α] [Fintype I] {l : Filter τ}
    (order : ℝ) (ho : 0<order) (w : τ→I→ℝ) (w₀ : I→ℝ) (n r : I→ℕ)
    (p : τ→I→α→ℝ) (q : I→α→ℝ) (den : τ→ℝ) (D : ℝ) (hD : D≠0)
    (hw : ∀i,Tendsto (fun t=>w t i) l (nhds (w₀ i))) (hd : Tendsto den l (nhds D))
    (hwt : ∀t i,0≤w t i) (hscore : ∀t i,0≤evenness (n i) (entropy order (p t i)) ∧
      evenness (n i) (entropy order (p t i))≤1)
    (hq : ∀i, w₀ i≠0 → ∀a, 0≤q i a) (hnorm : ∀i, w₀ i≠0 → ∑a,q i a=1)
    (hconv : ∀i,w₀ i≠0 → ∀a,Tendsto (fun t=>p t i a) l (nhds (q i a)))
    (hr : ∀i, w₀ i≠0 → 0<r i ∧ r i≤n i)
    (hone : ∀i, w₀ i≠0 → r i=1 → ∃a, q i=fun j=>if j=a then 1 else 0) :
    Tendsto (fun t => (∑i,w₀ i*evenness (r i) (entropy order (q i)))/D-
      (∑i,w t i*evenness (n i) (entropy order (p t i)))/den t) l
      (nhds ((∑i,w₀ i*correction (n i) (r i) (entropy order (q i)))/D)) := by
  let old := fun i => evenness (n i) (entropy order (q i))
  have hs (i) : Tendsto (fun t => w t i*evenness (n i) (entropy order (p t i))) l (nhds (w₀ i*old i)) := by
    by_cases hz : w₀ i=0
    · rw [hz,zero_mul]
      exact squeeze_zero (fun t=>mul_nonneg (hwt t i) (hscore t i).1)
        (fun t=>mul_le_of_le_one_right (hwt t i) (hscore t i).2) (hz ▸ hw i)
    · apply (hw i).mul
      dsimp [old,evenness]
      by_cases hn : n i=1
      · simpa only [hn,↓reduceIte] using (tendsto_const_nhds (x:=(1:ℝ)) (f:=l))
      · simp only [hn,↓reduceIte]
        exact (entropy_tendsto ho (fun t => p t i) (q i) (hq i hz) (hnorm i hz) (hconv i hz)).div_const _
  have he (i) : w₀ i*evenness (r i) (entropy order (q i))-w₀ i*old i=
      w₀ i*correction (n i) (r i) (entropy order (q i)) := by
    by_cases hz : w₀ i=0
    · simp [hz]
    rw [←mul_sub,evenness_difference (hr i hz).1 (hr i hz).2 _ (fun h => by
      obtain ⟨a,ha⟩ := hone i hz h
      rw [ha,entropy_singleton ho])]
  have out := (tendsto_const_nhds (x:=(∑i,w₀ i*evenness (r i) (entropy order (q i)))/D) (f:=l)).sub
    ((tendsto_finset_sum univ (fun i _ => hs i)).div hd hD)
  convert out using 2
  rw [←sub_div,←sum_sub_distrib]
  simp only [he]

end
end TreeInference.Sections
