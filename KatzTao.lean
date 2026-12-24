module

public import KatzTao.Power
public import KatzTao.Short
public import KatzTao.Slopes
public import KatzTao.Exponents
public import KatzTao.Closure
public import KatzTao.Range
public import KatzTao.Strict
public import KatzTao.TripleBound
public import KatzTao.Integer
public import KatzTao.Triangle
public import KatzTao.Model
public import KatzTao.ThreeImproved
public import KatzTao.Six
public import KatzTao.Window
public import KatzTao.Double
public import KatzTao.Next
public import KatzTao.JointBarrier

#check KatzTao.Double.four_slope
#check KatzTao.Double.weighted_entropy
#check KatzTao.Double.weighted_four
#check KatzTao.Double.strict_four
#print axioms KatzTao.Double.strict_four
#print axioms KatzTao.Double.strict_entropy
#print axioms KatzTao.Double.with_deletion
#print axioms KatzTao.Double.weighted_entropy
#print axioms KatzTao.Double.weighted_four
#print axioms KatzTao.Double.four_slope
#print axioms KatzTao.Double.gain
#print axioms KatzTao.Double.weighted_injective
#print axioms KatzTao.Double.entropy

#check KatzTao.Flow.transport_joint
#print axioms KatzTao.Flow.transport_joint
#print axioms KatzTao.Flow.collisionTree

#check C3b.Cuts.zhangYeung
#check C3b.Cuts.exchange
#check C3b.Cuts.weighted_entropy_inequality
#check C3b.Cuts.c3b_real_upper_bound
#check C3b.Cuts.c_all_abelian_upper_bound
#print axioms C3b.exists_cond_copy
#print axioms C3b.Cuts.zhangYeung
#print axioms C3b.Cuts.step
#print axioms C3b.Cuts.iterate
#print axioms C3b.Cuts.exchange
#print axioms C3b.Cuts.transfer
#print axioms C3b.Cuts.graph
#print axioms C3b.Cuts.fromZY
#print axioms C3b.Cuts.zy_bound
#print axioms C3b.Cuts.twice
#print axioms C3b.Cuts.certificate
#print axioms C3b.Cuts.weighted_entropy_inequality_diff_inj
#print axioms C3b.Cuts.weighted_entropy_inequality
#print axioms C3b.Cuts.weighted_entropy_inequality_universal
#print axioms C3b.Cuts.c_all_abelian_upper_bound
#print axioms C3b.Cuts.c3b_real_upper_bound
#print axioms C3b.Cuts.gain

#check KatzTao.Barrier.Joint.optimal
#print axioms KatzTao.Barrier.Joint.bound
#print axioms KatzTao.Barrier.Joint.both
#print axioms KatzTao.Barrier.Joint.model
#print axioms KatzTao.Barrier.Joint.optimal

#check KatzTao.Barrier.Local.ordered
#print axioms KatzTao.Barrier.Local.tests
#print axioms KatzTao.Barrier.Local.small
#print axioms KatzTao.Barrier.Local.large
#print axioms KatzTao.Barrier.Local.edge
#print axioms KatzTao.Barrier.Local.lift
#print axioms KatzTao.Barrier.Local.old
#print axioms KatzTao.Barrier.Local.ordered
#print axioms KatzTao.Barrier.Local.sumProduct

-- The triangle bound and its scalar model

#check KatzTao.Triangle.four_slope
#check KatzTao.Triangle.weighted_four
#check KatzTao.Triangle.strict_four
#check KatzTao.Barrier.Triangle.optimal
#print axioms KatzTao.Flow.triangleFork
#print axioms KatzTao.Flow.triangleTree
#print axioms KatzTao.Triangle.with_deletion
#print axioms KatzTao.Triangle.weighted_entropy
#print axioms KatzTao.Triangle.weighted_four
#print axioms KatzTao.Triangle.four_slope
#print axioms KatzTao.Triangle.strict_entropy
#print axioms KatzTao.Triangle.strict_four
#print axioms KatzTao.Triangle.gain
#print axioms KatzTao.Flow.Cut.loss_le_one
#print axioms KatzTao.Barrier.Triangle.bound
#print axioms KatzTao.Barrier.Triangle.model
#print axioms KatzTao.Barrier.Triangle.optimal
#print axioms KatzTao.Barrier.Triangle.simultaneous

#check C3b.Tilt.weighted_entropy_inequality
#check C3b.Tilt.c3b_real_upper_bound
#check KatzTao.Ordered.tilted_power
#print axioms KatzTao.Triangle.three_conditional
#print axioms KatzTao.Triangle.comparison
#print axioms C3b.Tilt.valid
#print axioms C3b.Tilt.certificate_pair
#print axioms C3b.Tilt.certificate_join
#print axioms C3b.Tilt.weighted_entropy_inequality
#print axioms C3b.Tilt.c_all_abelian_upper_bound
#print axioms C3b.Tilt.c3b_real_upper_bound
#print axioms C3b.Tilt.gain
#print axioms KatzTao.Ordered.tilted_power
#print axioms KatzTao.Ordered.strict_tilted

#check KatzTao.Six.six_slope
#print axioms KatzTao.Six.entropy
#print axioms KatzTao.Six.bridge
#print axioms KatzTao.Six.six_slope
#print axioms KatzTao.Six.six_vector
#print axioms KatzTao.Six.five_slope
#print axioms KatzTao.Six.six_example
#print axioms KatzTao.Six.gain

#check KatzTao.Integer.normalized
#check KatzTao.Integer.unnormalized
#check KatzTao.Integer.fivefold_ordered
#check KatzTao.Integer.refined_window
#print axioms KatzTao.Integer.ordered_growth
#print axioms KatzTao.Integer.fivefold
#print axioms KatzTao.Integer.fivefold_ordered
#print axioms KatzTao.Integer.fivefold_small
#print axioms KatzTao.Integer.refined_window
#print axioms KatzTao.Integer.normalized
#print axioms KatzTao.Integer.unnormalized

-- Earlier bounds and certificates
#check KatzTao.Ordered.four_slope
#check KatzTao.Ordered.weighted_four
#check KatzTao.Ordered.weighted_entropy
#check KatzTao.Ordered.with_deletion
#check KatzTao.Ordered.strict_four
#check KatzTao.Barrier.independent
#check KatzTao.Barrier.beyond
#print axioms KatzTao.Ordered.four_slope
#print axioms KatzTao.Ordered.weighted_four
#print axioms KatzTao.Ordered.weighted_entropy
#print axioms KatzTao.Ordered.with_deletion
#print axioms KatzTao.Ordered.strict_entropy
#print axioms KatzTao.Ordered.strict_four
#print axioms KatzTao.Ordered.gain
#print axioms KatzTao.Flow.delete_rectangle
#print axioms KatzTao.Flow.copy_square
#print axioms KatzTao.Flow.fork
#print axioms KatzTao.Flow.seed_split
#print axioms KatzTao.Flow.tree
#print axioms KatzTao.Barrier.no_split
#print axioms KatzTao.Barrier.independent
#print axioms KatzTao.Barrier.beyond

#check KatzTao.Flow.four_slope
#check KatzTao.Flow.weighted_four
#check KatzTao.Flow.weighted_entropy
#print axioms KatzTao.Flow.four_slope
#print axioms KatzTao.Flow.weighted_four
#print axioms KatzTao.Flow.weighted_entropy
#print axioms KatzTao.Flow.gain
#print axioms KatzTao.Flow.three_conditional
#print axioms KatzTao.Flow.comparison

#check KatzTao.Barrier.optimal
#check KatzTao.Barrier.optimal_full
#print axioms KatzTao.Barrier.optimal
#print axioms KatzTao.Barrier.optimal_full
#print axioms KatzTao.Barrier.full

#check KatzTao.Ordered.three_conditional
#check KatzTao.Ordered.three_power
#check KatzTao.Ordered.three_slope
#print axioms KatzTao.Ordered.three_conditional
#print axioms KatzTao.Ordered.comparison
#print axioms C3b.certificate_join
#print axioms KatzTao.Ordered.corners
#print axioms KatzTao.Ordered.join_box
#print axioms KatzTao.Ordered.three_power
#print axioms KatzTao.Ordered.missing_pos
#print axioms KatzTao.Ordered.three_slope

#check KatzTao.Three.three_slope
#print axioms KatzTao.Three.three_slope
#print axioms KatzTao.Three.saving_pos
#print axioms C3b.certificate_pair
#check KatzTao.Three.bounded
#print axioms KatzTao.Three.bounded
#print axioms KatzTao.Three.bounded_comparison

#check KatzTao.Integer.triangle
#check KatzTao.Integer.small_sum
#check KatzTao.Integer.window
#print axioms KatzTao.Integer.triangle
#print axioms KatzTao.Integer.sharp
#print axioms KatzTao.Integer.small_sum
#print axioms KatzTao.Integer.window
#print axioms KatzTao.Integer.comparison

#check KatzTao.Mid.four_slope
#print axioms KatzTao.Mid.four_slope
#print axioms KatzTao.Mid.strict_gain

#check KatzTao.Short.four_slope
#print axioms KatzTao.Short.four_slope
#print axioms KatzTao.Short.strict_gain

#print axioms KatzTao.Mid.six_slope
#print axioms KatzTao.Mid.six_vector
#print axioms KatzTao.Mid.five_slope
#print axioms KatzTao.Mid.six_example
#print axioms KatzTao.Mid.six_no_four
#print axioms KatzTao.Mid.five_no_four
