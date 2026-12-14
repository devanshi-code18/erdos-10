import E2
import Applications
import FiniteCertificate
import ExplicitExceptions
import FirstFour
import CoprimeRemainders

-- E2 (new)
#print axioms Erdos10.E2.FKG.harris_fkg_fails
#print axioms Erdos10.E2.FKG.order_23
#print axioms Erdos10.E2.FKG.order_89
#print axioms Erdos10.E2.Barrier.joint_prob
#print axioms Erdos10.E2.Barrier.bounded_order_barrier
#print axioms Erdos10.E2.Barrier.law_two
#print axioms Erdos10.E2.O1.sum_norm_pow_eq
#print axioms Erdos10.E2.O1.energy_ge
#print axioms Erdos10.E2.O1.fourier_moment_lower
#print axioms Erdos10.E2.O1.prop_O1
#print axioms Erdos10.E2.O1.route_fails
#print axioms Erdos10.E2.O1.prob_zero_or_ge
#print axioms Erdos10.E2.Blocks.blocks_inequality
#print axioms Erdos10.E2.Blocks.sum_ee_val
#print axioms Erdos10.E2.Blocks.forces_far_from_uniform
#print axioms Erdos10.E2.Blocks.converse
#print axioms Erdos10.E2.Legacy.dirichlet_statement
#print axioms Erdos10.E2.Legacy.progressions

#print axioms Erdos10.E2.Weight.lem_weight
#print axioms Erdos10.E2.Weight.four_powers_iff
#print axioms Erdos10.E2.Weight.five_powers_needs
#print axioms Erdos10.E2.Weight.even_reduction
#print axioms Erdos10.E2.Elementary.l1_level
#print axioms Erdos10.E2.Elementary.mersenne_subgroup
#print axioms Erdos10.E2.Transfer.transfer
#print axioms Erdos10.E2.Transfer.transfer_budget
#print axioms Erdos10.E2.Borrow.bit_r
#print axioms Erdos10.E2.Borrow.wt_sub
#print axioms Erdos10.E2.Borrow.cyl_bijective
#print axioms Erdos10.E2.Borrow.cyl_count
#print axioms Erdos10.E2.Borrow.cyl_count_sharp
#print axioms Erdos10.E2.Equiv.local_pattern
#print axioms Erdos10.E2.Equiv.comparable
#print axioms Erdos10.E2.Equiv.comparable_iff
#print axioms Erdos10.E2.CRT.crt_block
#print axioms Erdos10.E2.CRT.size_bounds
#print axioms Erdos10.E2.CRT.free_of_small_order

#print axioms Erdos10.E2.RealThreshold.necessity_odd
#print axioms Erdos10.E2.RealThreshold.necessity_even
#print axioms Erdos10.E2.RealThreshold.threshold_one
#print axioms Erdos10.E2.RealThreshold.threshold_two
#print axioms Erdos10.E2.RealThreshold.threshold_three
#print axioms Erdos10.E2.Adjoin.adjoin
#print axioms Erdos10.E2.Adjoin.barrier_adjoined
#print axioms Erdos10.E2.Adjoin.marginals

#print axioms Erdos10.E2.Adversarial.adversarial_30_1
#print axioms Erdos10.E2.Adversarial.adversarial_30_2
#print axioms Erdos10.E2.Adversarial.adversarial_60_1
#print axioms Erdos10.E2.Adversarial.adversarial_60_2
#print axioms Erdos10.E2.Adversarial.shares
#print axioms Erdos10.E2.Heads.heads_16
#print axioms Erdos10.E2.Heads.heads_16_attained
#print axioms Erdos10.E2.Heads.head_primes_16
#print axioms Erdos10.E6.Heads.heads_48
#print axioms Erdos10.E6.Heads.head_primes_48
#print axioms Erdos10.E6.Heads.heads_60
#print axioms Erdos10.E6.Heads.head_primes_60
#print axioms Erdos10.E6.Heads.heads_64
#print axioms Erdos10.E6.Heads.head_primes_64
#print axioms Erdos10.E6.Heads.heads_72
#print axioms Erdos10.E6.Heads.head_primes_72
#print axioms Erdos10.E6.Heads.heads_80
#print axioms Erdos10.E6.Heads.head_primes_80
#print axioms Erdos10.E6.Heads.heads_96
#print axioms Erdos10.E6.Heads.head_primes_96
#print axioms Erdos10.E6.Heads.check_sound
#print axioms Erdos10.E6.Heads.count_eq
#print axioms Erdos10.E6.Heads.transfer

#print axioms Erdos10.E2.RealThreshold.threshold_four
#print axioms Erdos10.E2.Local.separated
#print axioms Erdos10.E2.Local.separated_count
#print axioms Erdos10.E2.Local.m_lower
#print axioms Erdos10.E2.Sparse.mersenne_iff
#print axioms Erdos10.E2.Sparse.two_ones_iff

#print axioms Erdos10.E2.R2.r2data_le_24

#print axioms Erdos10.E2.Atom.atom_two
#print axioms Erdos10.E2.Atom.two_cosets
#print axioms Erdos10.E2.Decouple.decouple
#print axioms Erdos10.E2.Decouple.two_unit

#print axioms Erdos10.E2.DeltaBounds.deltaTerm_eq_val
#print axioms Erdos10.E2.DeltaBounds.total_le_DeltaK
#print axioms Erdos10.E2.DeltaBounds.deltaFactorTerm_summable
#print axioms Erdos10.E2.DeltaBounds.prop_fixed_delta
#print axioms Erdos10.E2.DeltaBounds.prop_fixed_delta_E1

#print axioms Erdos10.E2.Quadrature.real_threshold
#print axioms Erdos10.E2.Quadrature.threshold_odd
#print axioms Erdos10.E2.Quadrature.threshold_even
#print axioms Erdos10.E2.Quadrature.gauss
#print axioms Erdos10.E2.Quadrature.Lp_pd
#print axioms Erdos10.E2.Quadrature.L1_pos
#print axioms Erdos10.E2.AtomEnergy.N3_sq_le
#print axioms Erdos10.E2.Cong.lift
#print axioms Erdos10.E2.Cong.beta_energy

#print axioms Erdos10.E2.PPower.cong_ppower
#print axioms Erdos10.E2.BlocksCount.count_bound
#print axioms Erdos10.E2.BlocksCount.bhc_proof
#print axioms Erdos10.E2.BlocksCount.count_S
#print axioms Erdos10.E2.BlocksCount.count_asymp
#print axioms Erdos10.E2.Bernoulli.bernoulli_sharp
#print axioms Erdos10.E2.Bernoulli.good_count
#print axioms Erdos10.E2.PPower.cong_ppower_of
#print axioms Erdos10.E2.Stepanov.twoDraw
#print axioms Erdos10.E2.PPower.jacobi_bound
#print axioms Erdos10.E2.Stepanov.Psi_ne_zero
#print axioms Erdos10.E2.Stepanov.card_mul_le
#print axioms Erdos10.E2.PPower.base_odd_sum
#print axioms Erdos10.E2.PPower.base_two_sum

-- Legacy (Lean 4.10 modules, rebuilt under the pin)
#print axioms Erdos10.exceptional_after_subtraction
#print axioms Erdos10.block_exception_lower_bound
#print axioms Erdos10.eventual_iff_polylog
#print axioms Erdos10.bounded_period_shift
#print axioms Erdos10.odd_prime_rep_from_successor
#print axioms Erdos10.three_powers_miss_30_mod_32
#print axioms Erdos10.successor_of_failed_two_at_31
#print axioms Erdos10.progressions_of_local_avoidance
#print axioms Erdos10.mersenne_cofactor_of_local_avoidance
#print axioms Erdos10.FiniteCertificate.bundles_valid
#print axioms Erdos10.FiniteCertificate.every_small_residue_covered
#print axioms Erdos10.FiniteCertificate.three_powers_avoid_primes_through_37
#print axioms Erdos10.ExplicitExceptions.certificate_valid
#print axioms Erdos10.ExplicitExceptions.odd_exception
#print axioms Erdos10.ExplicitExceptions.even_exception
#print axioms Erdos10.ExplicitExceptions.witness_prime
#print axioms Erdos10.ExplicitExceptions.odd_representation
#print axioms Erdos10.ExplicitExceptions.even_representation
#print axioms Erdos10.FirstFour.odd_certificate_valid
#print axioms Erdos10.FirstFour.odd_exception
#print axioms Erdos10.FirstFour.three_powers_miss_360_mod_512
#print axioms Erdos10.FirstFour.even_exception
#print axioms Erdos10.FirstFour.witness_prime
#print axioms Erdos10.FirstFour.odd_representation
#print axioms Erdos10.FirstFour.even_representation
#print axioms Erdos10.gcd_sub_two_pows_eq_mersenne
#print axioms Erdos10.pairwise_coprime_sub_two_pows
#print axioms Erdos10.E2.WG.orbit_bound
#print axioms Erdos10.E2.WG.few_trans_card
#print axioms Erdos10.E2.WG.twist
#print axioms Erdos10.E2.WG.freq_inj
#print axioms Erdos10.E2.WG.factor
#print axioms Erdos10.E2.WG.bad_mass
#print axioms Erdos10.E2.WG.Pz_bound
#print axioms Erdos10.E2.WG.ball_sum_bound
#print axioms Erdos10.E2.WG.high_cond
#print axioms Erdos10.E2.WG.duality
#print axioms Erdos10.E2.WG.fhat_P
#print axioms Erdos10.E2.WG.P_ball_le
#print axioms Erdos10.E2.WG.floor_main
#print axioms Erdos10.E2.WG.gamma_floor
#print axioms Erdos10.E2.WG.box_cover
#print axioms Erdos10.E2.WG.linf_floor
#print axioms Erdos10.E2.WG.class_floor
#print axioms Erdos10.E2.WG.wsum_grh
#print axioms Erdos10.E2.WG.nonprime_mass
#print axioms Erdos10.E2.WG.heavy_card
#print axioms Erdos10.E2.WG.heavy_weight
#print axioms Erdos10.E2.WG.good_sum_lower
#print axioms Erdos10.E2.WG.reduction
#print axioms Erdos10.E2.WG.parseval_w
#print axioms Erdos10.E2.WG.amass_cs
#print axioms Erdos10.E2.WG.choose_ge
#print axioms Erdos10.E2.WG.cs_point
#print axioms Erdos10.E2.WG.cs_budget
#print axioms Erdos10.E2.WG.cs_cost_ge
#print axioms Erdos10.E2.WG.cs_cost_ustar
#print axioms Erdos10.E2.WG.cs_min_eq_cRH
#print axioms Erdos10.E2.WG.cs_budget_cRH
#print axioms Erdos10.E2.WG.cRH_bounds
