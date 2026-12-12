import Rainbow
import Lean
open Lean
set_option pp.funBinderTypes true

#check Rainbow.Cuts.merge_commute
#check Rainbow.Cuts.with_ready
#check Rainbow.Cuts.packet_progress
#check Rainbow.Cuts.grow_aux
#check Rainbow.Cuts.trim_aux
#check Rainbow.Cuts.reserve_aux
#check Rainbow.Routes.exact_host
#check Rainbow.Routes.rename
#check Rainbow.Routes.base_host
#check Rainbow.Routes.grow
#check Rainbow.Routes.every_order
#check Rainbow.Routes.parameters
#check Rainbow.Routes.universal_fence
#check Rainbow.Routes.allowance_count
#check Rainbow.Routes.credit_step
#check Rainbow.Routes.band
#check Rainbow.Routes.trimmed_sum
#check Rainbow.Routes.terminal
#check Rainbow.any_budget
#check Rainbow.Barrier.axis_allocation
#check Rainbow.Barrier.axis
#check Rainbow.scale_large
#check Rainbow.budget_of_divisors
#check Rainbow.eventual_budget
#check Rainbow.square_budget
#check Rainbow.strong_budget
#check Rainbow.Book.mass_eq
#check Rainbow.Book.twice_forward
#check Rainbow.Book.internal
#check Rainbow.Book.total_price
#check Rainbow.Book.price_cap
#check Rainbow.Book.star_price
#check Rainbow.Defect.clearing_dominates
#check Rainbow.Defect.clearing
#check Rainbow.mem_pairs
#check Rainbow.mem_nbr
#check Rainbow.mass_mono
#check Rainbow.Caps.sub
#check Rainbow.mass_sum
#check Rainbow.mass_le
#check Rainbow.mass_bound
#check Rainbow.mass_rows
#check Rainbow.across
#check Rainbow.degree_bound
#check Rainbow.mass_drop
#check Rainbow.remove_loss
#check Rainbow.Routes.missed
#check Rainbow.Routes.crossing
#check Rainbow.Routes.alternative
#check Rainbow.Defect.nested_cuts
#check Rainbow.Defect.deficit_budget
#check Rainbow.Defect.uniform_account
#check Rainbow.Barrier.heavy_dense
#check Rainbow.Barrier.heavy_obstruction
#check Rainbow.Barrier.bipartite_branch
#check Rainbow.Barrier.disjoint_orders
#check Rainbow.Barrier.dichotomy
#check Rainbow.Joint.local_iff_layered
#check Rainbow.Joint.layered_obstruction
#check Rainbow.Joint.layered_colourable
#check Rainbow.Joint.chromatic_test
#check Rainbow.Joint.chromatic_obstruction
#check Rainbow.Joint.six_clique
#check Rainbow.Joint.double_clique
#check Rainbow.Routes.narrow_of_failure
#check Rainbow.Routes.control_after
#check Rainbow.Routes.force_block
#check Rainbow.Routes.profile_bound
#check Rainbow.Routes.bounded_mass
#check Rainbow.Barrier.pull
#check Rainbow.Barrier.collapse
#check Rainbow.Barrier.necessary
#check Rainbow.Barrier.universal
#check Rainbow.Barrier.exact_linear
#check Rainbow.Barrier.cutoff
#check Rainbow.cubeScale_pow
#check Rainbow.scale_budget
#check Rainbow.Routes.indexed_paint
#check Rainbow.Routes.fenced_paint
#check Rainbow.Joint.peel
#check Rainbow.Joint.five_rows
#check Rainbow.Joint.five_split
#check Rainbow.Joint.five
#check Rainbow.Routes.divisor_pos
#check Rainbow.Routes.simultaneous_budget
#check Rainbow.Routes.cube_fit
#check Rainbow.Routes.robust_budget
#check Rainbow.Graph.OrderedSplit.split
#check Rainbow.Graph.ordered_of_copy
#check Rainbow.Graph.simultaneous_ordered
#check Rainbow.Tiers.regular
#check Rainbow.Tiers.Regular.log_bound
#check Rainbow.Routes.survives
#check Rainbow.Routes.masked_caps
#check Rainbow.Routes.masked_loss
#check Rainbow.Routes.resilient
#check Rainbow.Barrier.count
#check Rainbow.Barrier.paint_conflict
#check Rainbow.Barrier.seven
#check Rainbow.Joint.local_of_slot
#check Rainbow.Joint.joint
#check Rainbow.Joint.five_necessary
#check Rainbow.Joint.upper
#check Rainbow.Joint.linear
#check Rainbow.Joint.linear_of_nonlocal
#check Rainbow.Joint.cutoff
#check Rainbow.Joint.lift_layered
#check Rainbow.Joint.slots_iff_layered
#check Rainbow.Joint.ordered_subdivision
#check Rainbow.Joint.joint_iff_layered
#check Rainbow.Joint.layered_upper
#check Rainbow.Graph.copy_of_degrees
#check Rainbow.Graph.linear_lower
#check Rainbow.Joint.reserve
#check Rainbow.Joint.tally
#check Rainbow.Joint.realize_slot
#check Rainbow.Joint.model_iff
#check Rainbow.Routes.moment
#check Rainbow.Routes.routed_copy
#check Rainbow.Routes.from_block
#check Rainbow.Routes.subdivision_budget
#check Rainbow.Routes.middle_of_obstruction
#check Rainbow.Routes.middle
#check Rainbow.Routes.many_edges
#check Rainbow.Routes.complete_order
#check Rainbow.Routes.both_large
#check Rainbow.Routes.light_at
#check Rainbow.Routes.short_lists
#check Rainbow.Routes.unlisted
#check Rainbow.Routes.routing
#check Rainbow.Routes.capacity
#check Rainbow.Routes.obstruction
#check Rainbow.Routes.overload
#check Rainbow.Tiers.paint
#check Rainbow.Unequal.construct
#check Rainbow.Unequal.transport
#check Rainbow.Book.paint_mass
#check Rainbow.Book.paired
#check Rainbow.Book.pay
#check Rainbow.Book.row_ok
#check Rainbow.Book.collect
#check Rainbow.Joint.Petals.simple
#check Rainbow.Joint.Petals.slots
#check Rainbow.Joint.Petals.no_split
#check Rainbow.Joint.Petals.no_labels
#check Rainbow.Joint.Petals.separated
#check Rainbow.Routes.residual
#check Rainbow.Routes.above_cap
#check Rainbow.Routes.profile_layers
#check Rainbow.Realization.glue_sym
#check Rainbow.Realization.glue_mass
#check Rainbow.Realization.glue_cycle
#check Rainbow.Realization.on_set
#check Rainbow.realize
#check Rainbow.Rectangle.mem_live
#check Rainbow.Rectangle.total_live
#check Rainbow.Rectangle.debit
#check Rainbow.Rectangle.fill
#check Rainbow.Routes.flip
#check Rainbow.Routes.distinct
#check Rainbow.Routes.off_rich
#check Rainbow.Joint.turn
#check Rainbow.Joint.check_slot
#check Rainbow.Joint.check_failure
#check Rainbow.Joint.forced_roles
#check Rainbow.Joint.glued
#check Rainbow.Joint.direct
#check Rainbow.Joint.chain
#check Rainbow.Joint.rectangle_rule_forced
#check Rainbow.Joint.covered_forces
#check Rainbow.Joint.legal_of_slots
#check Rainbow.Joint.mixed
#check Rainbow.Joint.covered_dichotomy
#check Rainbow.Unequal.assign
#check Rainbow.Unequal.rows
#check Rainbow.Graph.edge_insert
#check Rainbow.Cone.saturation
#check Rainbow.Joint.Sharp.slots
#check Rainbow.Joint.Sharp.binary
#check Rainbow.Joint.Sharp.needs_five
#check Rainbow.Joint.Sharp.core_slots
#check Rainbow.Joint.Sharp.pin_slots
#check Rainbow.Joint.Sharp.simple
#check Rainbow.Joint.Sharp.no_four
#check Rainbow.Joint.Sharp.ordered
#check Rainbow.Joint.Sharp.sharp
#check Rainbow.Joint.Sharp.sizes
#check Rainbow.Joint.Sharp.degeneracy
#check Rainbow.Book.paint_sym
#check Rainbow.Book.count_same
#check Rainbow.Book.row_palette
#check Rainbow.Book.few_light
#check Rainbow.Book.small_row
#check Rainbow.Book.mem_sel
#check Rainbow.Book.all_count
#check Rainbow.Book.smaller
#check Rainbow.Book.split_count
#check Rainbow.Book.swap_count
#check Rainbow.Book.times
#check Rainbow.Book.below
#check Rainbow.Book.by_label
#check Rainbow.Book.freq_sum
#check Rainbow.Book.mem_pop
#check Rainbow.Book.pop_bound
#check Rainbow.Book.total_rows
#check Rainbow.Book.both
#check Rainbow.Tiers.append
#check Rainbow.Tiers.stack
#check Rainbow.Tiers.universal_plan
#check Rainbow.Joint.staircase
#check Rainbow.Routes.subdivided_paths
#check Rainbow.Routes.realize_copy
#check Rainbow.Routes.place_available
#check Rainbow.Joint.synchronize
#check Rainbow.Joint.pull_slot
#check Rainbow.Joint.Three.distinct
#check Rainbow.Joint.Three.thick
#check Rainbow.Joint.Three.odd
#check Rainbow.Joint.Three.axis
#check Rainbow.Joint.Three.old_copy
#check Rainbow.Joint.Three.separation
#check Rainbow.Joint.degree_two
#check Rainbow.Joint.four_cycle
#check Rainbow.Joint.cyclic_upper
#check Rainbow.Joint.least_orders
#check Rainbow.Joint.triple_orders
#check Rainbow.Book.bright_size
#check Rainbow.Book.cap_many
#check Rainbow.Book.star_fiber
#check Rainbow.Book.short_lists
#check Rainbow.Book.unlisted
#check Rainbow.Tiers.copy_split
#check Rainbow.Joint.reverse_parallel
#check Rainbow.Joint.reverse_multiple
#check Rainbow.Joint.bipartite_lower
#check Rainbow.Joint.beyond_linear
#check Rainbow.Joint.exclusive
#check Rainbow.Joint.middle_lower
#check Rainbow.Joint.local_triple
#check Rainbow.Joint.linear_base
#check Rainbow.Joint.triple_obstruction
#check Rainbow.Joint.triple_dichotomy
#check Rainbow.Unequal.debit
#check Rainbow.Joint.static_iff
#check Rainbow.Joint.two_forests
#check Rainbow.Joint.same_set
#check Rainbow.Joint.density_tests
#check Rainbow.Joint.recovers
#check Rainbow.Joint.Three.moving
#check Rainbow.Joint.Three.strict
#check Rainbow.Tiers.Rows.extend
#check Rainbow.Tiers.extend
#check Rainbow.Tiers.finite_upper
#check Rainbow.Tiers.upper
#check Rainbow.Tiers.simultaneous
#check Rainbow.Cuts.refund
#check Rainbow.Cuts.spent
#check Rainbow.Cuts.afford
#check Rainbow.Cuts.splitCut
#check Rainbow.Cuts.star
#check Rainbow.Cuts.pull
#check Rainbow.Cuts.pullMany
#check Rainbow.Cuts.base
#check Rainbow.Cuts.emptyReady
#check Rainbow.Cuts.manyZero
#check Rainbow.Cuts.manyOne
#check Rainbow.Cuts.stepEdges
#check Rainbow.Cuts.twice
#check Rainbow.Cuts.cross
#check Rainbow.Cuts.least
#check Rainbow.Cuts.clusters
#check Rainbow.Cuts.stars
#check Rainbow.Cuts.grow
#check Rainbow.Cuts.mass_le
#check Rainbow.Cuts.total_le
#check Rainbow.Cuts.mass_spend
#check Rainbow.Cuts.stillLarge
#check Rainbow.Cuts.trim
#check Rainbow.Cuts.reserve
#check Rainbow.Cuts.exactOrder
#check Rainbow.Cuts.extend
#check Rainbow.Cuts.save
#check Rainbow.Cuts.progress
#check Rainbow.Tiers.upperSizes
#check Rainbow.Cuts.splitSize
#check Rainbow.Routes.weighted_cover
#check Rainbow.Routes.weighted_tail
#print axioms Rainbow.Cuts.merge_commute
#print axioms Rainbow.Cuts.with_ready
#print axioms Rainbow.Cuts.packet_progress
#print axioms Rainbow.Cuts.grow_aux
#print axioms Rainbow.Cuts.trim_aux
#print axioms Rainbow.Cuts.reserve_aux
#print axioms Rainbow.Routes.exact_host
#print axioms Rainbow.Routes.rename
#print axioms Rainbow.Routes.base_host
#print axioms Rainbow.Routes.grow
#print axioms Rainbow.Routes.every_order
#print axioms Rainbow.Routes.parameters
#print axioms Rainbow.Routes.universal_fence
#print axioms Rainbow.Routes.allowance_count
#print axioms Rainbow.Routes.credit_step
#print axioms Rainbow.Routes.band
#print axioms Rainbow.Routes.trimmed_sum
#print axioms Rainbow.Routes.terminal
#print axioms Rainbow.any_budget
#print axioms Rainbow.Barrier.axis_allocation
#print axioms Rainbow.Barrier.axis
#print axioms Rainbow.scale_large
#print axioms Rainbow.budget_of_divisors
#print axioms Rainbow.eventual_budget
#print axioms Rainbow.square_budget
#print axioms Rainbow.strong_budget
#print axioms Rainbow.Book.mass_eq
#print axioms Rainbow.Book.twice_forward
#print axioms Rainbow.Book.internal
#print axioms Rainbow.Book.total_price
#print axioms Rainbow.Book.price_cap
#print axioms Rainbow.Book.star_price
#print axioms Rainbow.Defect.clearing_dominates
#print axioms Rainbow.Defect.clearing
#print axioms Rainbow.mem_pairs
#print axioms Rainbow.mem_nbr
#print axioms Rainbow.mass_mono
#print axioms Rainbow.Caps.sub
#print axioms Rainbow.mass_sum
#print axioms Rainbow.mass_le
#print axioms Rainbow.mass_bound
#print axioms Rainbow.mass_rows
#print axioms Rainbow.across
#print axioms Rainbow.degree_bound
#print axioms Rainbow.mass_drop
#print axioms Rainbow.remove_loss
#print axioms Rainbow.Routes.missed
#print axioms Rainbow.Routes.crossing
#print axioms Rainbow.Routes.alternative
#print axioms Rainbow.Defect.nested_cuts
#print axioms Rainbow.Defect.deficit_budget
#print axioms Rainbow.Defect.uniform_account
#print axioms Rainbow.Barrier.heavy_dense
#print axioms Rainbow.Barrier.heavy_obstruction
#print axioms Rainbow.Barrier.bipartite_branch
#print axioms Rainbow.Barrier.disjoint_orders
#print axioms Rainbow.Barrier.dichotomy
#print axioms Rainbow.Joint.local_iff_layered
#print axioms Rainbow.Joint.layered_obstruction
#print axioms Rainbow.Joint.layered_colourable
#print axioms Rainbow.Joint.chromatic_test
#print axioms Rainbow.Joint.chromatic_obstruction
#print axioms Rainbow.Joint.six_clique
#print axioms Rainbow.Joint.double_clique
#print axioms Rainbow.Routes.narrow_of_failure
#print axioms Rainbow.Routes.control_after
#print axioms Rainbow.Routes.force_block
#print axioms Rainbow.Routes.profile_bound
#print axioms Rainbow.Routes.bounded_mass
#print axioms Rainbow.Barrier.pull
#print axioms Rainbow.Barrier.collapse
#print axioms Rainbow.Barrier.necessary
#print axioms Rainbow.Barrier.universal
#print axioms Rainbow.Barrier.exact_linear
#print axioms Rainbow.Barrier.cutoff
#print axioms Rainbow.cubeScale_pow
#print axioms Rainbow.scale_budget
#print axioms Rainbow.Routes.indexed_paint
#print axioms Rainbow.Routes.fenced_paint
#print axioms Rainbow.Joint.peel
#print axioms Rainbow.Joint.five_rows
#print axioms Rainbow.Joint.five_split
#print axioms Rainbow.Joint.five
#print axioms Rainbow.Routes.divisor_pos
#print axioms Rainbow.Routes.simultaneous_budget
#print axioms Rainbow.Routes.cube_fit
#print axioms Rainbow.Routes.robust_budget
#print axioms Rainbow.Graph.OrderedSplit.split
#print axioms Rainbow.Graph.ordered_of_copy
#print axioms Rainbow.Graph.simultaneous_ordered
#print axioms Rainbow.Tiers.regular
#print axioms Rainbow.Tiers.Regular.log_bound
#print axioms Rainbow.Routes.survives
#print axioms Rainbow.Routes.masked_caps
#print axioms Rainbow.Routes.masked_loss
#print axioms Rainbow.Routes.resilient
#print axioms Rainbow.Barrier.count
#print axioms Rainbow.Barrier.paint_conflict
#print axioms Rainbow.Barrier.seven
#print axioms Rainbow.Joint.local_of_slot
#print axioms Rainbow.Joint.joint
#print axioms Rainbow.Joint.five_necessary
#print axioms Rainbow.Joint.upper
#print axioms Rainbow.Joint.linear
#print axioms Rainbow.Joint.linear_of_nonlocal
#print axioms Rainbow.Joint.cutoff
#print axioms Rainbow.Joint.lift_layered
#print axioms Rainbow.Joint.slots_iff_layered
#print axioms Rainbow.Joint.ordered_subdivision
#print axioms Rainbow.Joint.joint_iff_layered
#print axioms Rainbow.Joint.layered_upper
#print axioms Rainbow.Graph.copy_of_degrees
#print axioms Rainbow.Graph.linear_lower
#print axioms Rainbow.Joint.reserve
#print axioms Rainbow.Joint.tally
#print axioms Rainbow.Joint.realize_slot
#print axioms Rainbow.Joint.model_iff
#print axioms Rainbow.Routes.moment
#print axioms Rainbow.Routes.routed_copy
#print axioms Rainbow.Routes.from_block
#print axioms Rainbow.Routes.subdivision_budget
#print axioms Rainbow.Routes.middle_of_obstruction
#print axioms Rainbow.Routes.middle
#print axioms Rainbow.Routes.many_edges
#print axioms Rainbow.Routes.complete_order
#print axioms Rainbow.Routes.both_large
#print axioms Rainbow.Routes.light_at
#print axioms Rainbow.Routes.short_lists
#print axioms Rainbow.Routes.unlisted
#print axioms Rainbow.Routes.routing
#print axioms Rainbow.Routes.capacity
#print axioms Rainbow.Routes.obstruction
#print axioms Rainbow.Routes.overload
#print axioms Rainbow.Tiers.paint
#print axioms Rainbow.Unequal.construct
#print axioms Rainbow.Unequal.transport
#print axioms Rainbow.Book.paint_mass
#print axioms Rainbow.Book.paired
#print axioms Rainbow.Book.pay
#print axioms Rainbow.Book.row_ok
#print axioms Rainbow.Book.collect
#print axioms Rainbow.Joint.Petals.simple
#print axioms Rainbow.Joint.Petals.slots
#print axioms Rainbow.Joint.Petals.no_split
#print axioms Rainbow.Joint.Petals.no_labels
#print axioms Rainbow.Joint.Petals.separated
#print axioms Rainbow.Routes.residual
#print axioms Rainbow.Routes.above_cap
#print axioms Rainbow.Routes.profile_layers
#print axioms Rainbow.Realization.glue_sym
#print axioms Rainbow.Realization.glue_mass
#print axioms Rainbow.Realization.glue_cycle
#print axioms Rainbow.Realization.on_set
#print axioms Rainbow.realize
#print axioms Rainbow.Rectangle.mem_live
#print axioms Rainbow.Rectangle.total_live
#print axioms Rainbow.Rectangle.debit
#print axioms Rainbow.Rectangle.fill
#print axioms Rainbow.Routes.flip
#print axioms Rainbow.Routes.distinct
#print axioms Rainbow.Routes.off_rich
#print axioms Rainbow.Joint.turn
#print axioms Rainbow.Joint.check_slot
#print axioms Rainbow.Joint.check_failure
#print axioms Rainbow.Joint.forced_roles
#print axioms Rainbow.Joint.glued
#print axioms Rainbow.Joint.direct
#print axioms Rainbow.Joint.chain
#print axioms Rainbow.Joint.rectangle_rule_forced
#print axioms Rainbow.Joint.covered_forces
#print axioms Rainbow.Joint.legal_of_slots
#print axioms Rainbow.Joint.mixed
#print axioms Rainbow.Joint.covered_dichotomy
#print axioms Rainbow.Unequal.assign
#print axioms Rainbow.Unequal.rows
#print axioms Rainbow.Graph.edge_insert
#print axioms Rainbow.Cone.saturation
#print axioms Rainbow.Joint.Sharp.slots
#print axioms Rainbow.Joint.Sharp.binary
#print axioms Rainbow.Joint.Sharp.needs_five
#print axioms Rainbow.Joint.Sharp.core_slots
#print axioms Rainbow.Joint.Sharp.pin_slots
#print axioms Rainbow.Joint.Sharp.simple
#print axioms Rainbow.Joint.Sharp.no_four
#print axioms Rainbow.Joint.Sharp.ordered
#print axioms Rainbow.Joint.Sharp.sharp
#print axioms Rainbow.Joint.Sharp.sizes
#print axioms Rainbow.Joint.Sharp.degeneracy
#print axioms Rainbow.Book.paint_sym
#print axioms Rainbow.Book.count_same
#print axioms Rainbow.Book.row_palette
#print axioms Rainbow.Book.few_light
#print axioms Rainbow.Book.small_row
#print axioms Rainbow.Book.mem_sel
#print axioms Rainbow.Book.all_count
#print axioms Rainbow.Book.smaller
#print axioms Rainbow.Book.split_count
#print axioms Rainbow.Book.swap_count
#print axioms Rainbow.Book.times
#print axioms Rainbow.Book.below
#print axioms Rainbow.Book.by_label
#print axioms Rainbow.Book.freq_sum
#print axioms Rainbow.Book.mem_pop
#print axioms Rainbow.Book.pop_bound
#print axioms Rainbow.Book.total_rows
#print axioms Rainbow.Book.both
#print axioms Rainbow.Tiers.append
#print axioms Rainbow.Tiers.stack
#print axioms Rainbow.Tiers.universal_plan
#print axioms Rainbow.Joint.staircase
#print axioms Rainbow.Routes.subdivided_paths
#print axioms Rainbow.Routes.realize_copy
#print axioms Rainbow.Routes.place_available
#print axioms Rainbow.Joint.synchronize
#print axioms Rainbow.Joint.pull_slot
#print axioms Rainbow.Joint.Three.distinct
#print axioms Rainbow.Joint.Three.thick
#print axioms Rainbow.Joint.Three.odd
#print axioms Rainbow.Joint.Three.axis
#print axioms Rainbow.Joint.Three.old_copy
#print axioms Rainbow.Joint.Three.separation
#print axioms Rainbow.Joint.degree_two
#print axioms Rainbow.Joint.four_cycle
#print axioms Rainbow.Joint.cyclic_upper
#print axioms Rainbow.Joint.least_orders
#print axioms Rainbow.Joint.triple_orders
#print axioms Rainbow.Book.bright_size
#print axioms Rainbow.Book.cap_many
#print axioms Rainbow.Book.star_fiber
#print axioms Rainbow.Book.short_lists
#print axioms Rainbow.Book.unlisted
#print axioms Rainbow.Tiers.copy_split
#print axioms Rainbow.Joint.reverse_parallel
#print axioms Rainbow.Joint.reverse_multiple
#print axioms Rainbow.Joint.bipartite_lower
#print axioms Rainbow.Joint.beyond_linear
#print axioms Rainbow.Joint.exclusive
#print axioms Rainbow.Joint.middle_lower
#print axioms Rainbow.Joint.local_triple
#print axioms Rainbow.Joint.linear_base
#print axioms Rainbow.Joint.triple_obstruction
#print axioms Rainbow.Joint.triple_dichotomy
#print axioms Rainbow.Unequal.debit
#print axioms Rainbow.Joint.static_iff
#print axioms Rainbow.Joint.two_forests
#print axioms Rainbow.Joint.same_set
#print axioms Rainbow.Joint.density_tests
#print axioms Rainbow.Joint.recovers
#print axioms Rainbow.Joint.Three.moving
#print axioms Rainbow.Joint.Three.strict
#print axioms Rainbow.Tiers.Rows.extend
#print axioms Rainbow.Tiers.extend
#print axioms Rainbow.Tiers.finite_upper
#print axioms Rainbow.Tiers.upper
#print axioms Rainbow.Tiers.simultaneous
#print axioms Rainbow.Cuts.refund
#print axioms Rainbow.Cuts.spent
#print axioms Rainbow.Cuts.afford
#print axioms Rainbow.Cuts.splitCut
#print axioms Rainbow.Cuts.star
#print axioms Rainbow.Cuts.pull
#print axioms Rainbow.Cuts.pullMany
#print axioms Rainbow.Cuts.base
#print axioms Rainbow.Cuts.emptyReady
#print axioms Rainbow.Cuts.manyZero
#print axioms Rainbow.Cuts.manyOne
#print axioms Rainbow.Cuts.stepEdges
#print axioms Rainbow.Cuts.twice
#print axioms Rainbow.Cuts.cross
#print axioms Rainbow.Cuts.least
#print axioms Rainbow.Cuts.clusters
#print axioms Rainbow.Cuts.stars
#print axioms Rainbow.Cuts.grow
#print axioms Rainbow.Cuts.mass_le
#print axioms Rainbow.Cuts.total_le
#print axioms Rainbow.Cuts.mass_spend
#print axioms Rainbow.Cuts.stillLarge
#print axioms Rainbow.Cuts.trim
#print axioms Rainbow.Cuts.reserve
#print axioms Rainbow.Cuts.exactOrder
#print axioms Rainbow.Cuts.extend
#print axioms Rainbow.Cuts.save
#print axioms Rainbow.Cuts.progress
#print axioms Rainbow.Tiers.upperSizes
#print axioms Rainbow.Cuts.splitSize
#print axioms Rainbow.Routes.weighted_cover
#print axioms Rainbow.Routes.weighted_tail
#print Rainbow.Cuts.merge_commute
#print Rainbow.Cuts.with_ready
#print Rainbow.Cuts.packet_progress
#print Rainbow.Cuts.grow_aux
#print Rainbow.Cuts.trim_aux
#print Rainbow.Cuts.reserve_aux
#print Rainbow.Routes.exact_host
#print Rainbow.Routes.rename
#print Rainbow.Routes.base_host
#print Rainbow.Routes.grow
#print Rainbow.Routes.every_order
#print Rainbow.Routes.parameters
#print Rainbow.Routes.universal_fence
#print Rainbow.Routes.allowance_count
#print Rainbow.Routes.credit_step
#print Rainbow.Routes.band
#print Rainbow.Routes.trimmed_sum
#print Rainbow.Routes.terminal
#print Rainbow.any_budget
#print Rainbow.Barrier.axis_allocation
#print Rainbow.Barrier.axis
#print Rainbow.scale_large
#print Rainbow.budget_of_divisors
#print Rainbow.eventual_budget
#print Rainbow.square_budget
#print Rainbow.strong_budget
#print Rainbow.Book.mass_eq
#print Rainbow.Book.twice_forward
#print Rainbow.Book.internal
#print Rainbow.Book.total_price
#print Rainbow.Book.price_cap
#print Rainbow.Book.star_price
#print Rainbow.Defect.clearing_dominates
#print Rainbow.Defect.clearing
#print Rainbow.mem_pairs
#print Rainbow.mem_nbr
#print Rainbow.mass_mono
#print Rainbow.Caps.sub
#print Rainbow.mass_sum
#print Rainbow.mass_le
#print Rainbow.mass_bound
#print Rainbow.mass_rows
#print Rainbow.across
#print Rainbow.degree_bound
#print Rainbow.mass_drop
#print Rainbow.remove_loss
#print Rainbow.Routes.missed
#print Rainbow.Routes.crossing
#print Rainbow.Routes.alternative
#print Rainbow.Defect.nested_cuts
#print Rainbow.Defect.deficit_budget
#print Rainbow.Defect.uniform_account
#print Rainbow.Barrier.heavy_dense
#print Rainbow.Barrier.heavy_obstruction
#print Rainbow.Barrier.bipartite_branch
#print Rainbow.Barrier.disjoint_orders
#print Rainbow.Barrier.dichotomy
#print Rainbow.Joint.local_iff_layered
#print Rainbow.Joint.layered_obstruction
#print Rainbow.Joint.layered_colourable
#print Rainbow.Joint.chromatic_test
#print Rainbow.Joint.chromatic_obstruction
#print Rainbow.Joint.six_clique
#print Rainbow.Joint.double_clique
#print Rainbow.Routes.narrow_of_failure
#print Rainbow.Routes.control_after
#print Rainbow.Routes.force_block
#print Rainbow.Routes.profile_bound
#print Rainbow.Routes.bounded_mass
#print Rainbow.Barrier.pull
#print Rainbow.Barrier.collapse
#print Rainbow.Barrier.necessary
#print Rainbow.Barrier.universal
#print Rainbow.Barrier.exact_linear
#print Rainbow.Barrier.cutoff
#print Rainbow.cubeScale_pow
#print Rainbow.scale_budget
#print Rainbow.Routes.indexed_paint
#print Rainbow.Routes.fenced_paint
#print Rainbow.Joint.peel
#print Rainbow.Joint.five_rows
#print Rainbow.Joint.five_split
#print Rainbow.Joint.five
#print Rainbow.Routes.divisor_pos
#print Rainbow.Routes.simultaneous_budget
#print Rainbow.Routes.cube_fit
#print Rainbow.Routes.robust_budget
#print Rainbow.Graph.OrderedSplit.split
#print Rainbow.Graph.ordered_of_copy
#print Rainbow.Graph.simultaneous_ordered
#print Rainbow.Tiers.regular
#print Rainbow.Tiers.Regular.log_bound
#print Rainbow.Routes.survives
#print Rainbow.Routes.masked_caps
#print Rainbow.Routes.masked_loss
#print Rainbow.Routes.resilient
#print Rainbow.Barrier.count
#print Rainbow.Barrier.paint_conflict
#print Rainbow.Barrier.seven
#print Rainbow.Joint.local_of_slot
#print Rainbow.Joint.joint
#print Rainbow.Joint.five_necessary
#print Rainbow.Joint.upper
#print Rainbow.Joint.linear
#print Rainbow.Joint.linear_of_nonlocal
#print Rainbow.Joint.cutoff
#print Rainbow.Joint.lift_layered
#print Rainbow.Joint.slots_iff_layered
#print Rainbow.Joint.ordered_subdivision
#print Rainbow.Joint.joint_iff_layered
#print Rainbow.Joint.layered_upper
#print Rainbow.Graph.copy_of_degrees
#print Rainbow.Graph.linear_lower
#print Rainbow.Joint.reserve
#print Rainbow.Joint.tally
#print Rainbow.Joint.realize_slot
#print Rainbow.Joint.model_iff
#print Rainbow.Routes.moment
#print Rainbow.Routes.routed_copy
#print Rainbow.Routes.from_block
#print Rainbow.Routes.subdivision_budget
#print Rainbow.Routes.middle_of_obstruction
#print Rainbow.Routes.middle
#print Rainbow.Routes.many_edges
#print Rainbow.Routes.complete_order
#print Rainbow.Routes.both_large
#print Rainbow.Routes.light_at
#print Rainbow.Routes.short_lists
#print Rainbow.Routes.unlisted
#print Rainbow.Routes.routing
#print Rainbow.Routes.capacity
#print Rainbow.Routes.obstruction
#print Rainbow.Routes.overload
#print Rainbow.Tiers.paint
#print Rainbow.Unequal.construct
#print Rainbow.Unequal.transport
#print Rainbow.Book.paint_mass
#print Rainbow.Book.paired
#print Rainbow.Book.pay
#print Rainbow.Book.row_ok
#print Rainbow.Book.collect
#print Rainbow.Joint.Petals.simple
#print Rainbow.Joint.Petals.slots
#print Rainbow.Joint.Petals.no_split
#print Rainbow.Joint.Petals.no_labels
#print Rainbow.Joint.Petals.separated
#print Rainbow.Routes.residual
#print Rainbow.Routes.above_cap
#print Rainbow.Routes.profile_layers
#print Rainbow.Realization.glue_sym
#print Rainbow.Realization.glue_mass
#print Rainbow.Realization.glue_cycle
#print Rainbow.Realization.on_set
#print Rainbow.realize
#print Rainbow.Rectangle.mem_live
#print Rainbow.Rectangle.total_live
#print Rainbow.Rectangle.debit
#print Rainbow.Rectangle.fill
#print Rainbow.Routes.flip
#print Rainbow.Routes.distinct
#print Rainbow.Routes.off_rich
#print Rainbow.Joint.turn
#print Rainbow.Joint.check_slot
#print Rainbow.Joint.check_failure
#print Rainbow.Joint.forced_roles
#print Rainbow.Joint.glued
#print Rainbow.Joint.direct
#print Rainbow.Joint.chain
#print Rainbow.Joint.rectangle_rule_forced
#print Rainbow.Joint.covered_forces
#print Rainbow.Joint.legal_of_slots
#print Rainbow.Joint.mixed
#print Rainbow.Joint.covered_dichotomy
#print Rainbow.Unequal.assign
#print Rainbow.Unequal.rows
#print Rainbow.Graph.edge_insert
#print Rainbow.Cone.saturation
#print Rainbow.Joint.Sharp.slots
#print Rainbow.Joint.Sharp.binary
#print Rainbow.Joint.Sharp.needs_five
#print Rainbow.Joint.Sharp.core_slots
#print Rainbow.Joint.Sharp.pin_slots
#print Rainbow.Joint.Sharp.simple
#print Rainbow.Joint.Sharp.no_four
#print Rainbow.Joint.Sharp.ordered
#print Rainbow.Joint.Sharp.sharp
#print Rainbow.Joint.Sharp.sizes
#print Rainbow.Joint.Sharp.degeneracy
#print Rainbow.Book.paint_sym
#print Rainbow.Book.count_same
#print Rainbow.Book.row_palette
#print Rainbow.Book.few_light
#print Rainbow.Book.small_row
#print Rainbow.Book.mem_sel
#print Rainbow.Book.all_count
#print Rainbow.Book.smaller
#print Rainbow.Book.split_count
#print Rainbow.Book.swap_count
#print Rainbow.Book.times
#print Rainbow.Book.below
#print Rainbow.Book.by_label
#print Rainbow.Book.freq_sum
#print Rainbow.Book.mem_pop
#print Rainbow.Book.pop_bound
#print Rainbow.Book.total_rows
#print Rainbow.Book.both
#print Rainbow.Tiers.append
#print Rainbow.Tiers.stack
#print Rainbow.Tiers.universal_plan
#print Rainbow.Joint.staircase
#print Rainbow.Routes.subdivided_paths
#print Rainbow.Routes.realize_copy
#print Rainbow.Routes.place_available
#print Rainbow.Joint.synchronize
#print Rainbow.Joint.pull_slot
#print Rainbow.Joint.Three.distinct
#print Rainbow.Joint.Three.thick
#print Rainbow.Joint.Three.odd
#print Rainbow.Joint.Three.axis
#print Rainbow.Joint.Three.old_copy
#print Rainbow.Joint.Three.separation
#print Rainbow.Joint.degree_two
#print Rainbow.Joint.four_cycle
#print Rainbow.Joint.cyclic_upper
#print Rainbow.Joint.least_orders
#print Rainbow.Joint.triple_orders
#print Rainbow.Book.bright_size
#print Rainbow.Book.cap_many
#print Rainbow.Book.star_fiber
#print Rainbow.Book.short_lists
#print Rainbow.Book.unlisted
#print Rainbow.Tiers.copy_split
#print Rainbow.Joint.reverse_parallel
#print Rainbow.Joint.reverse_multiple
#print Rainbow.Joint.bipartite_lower
#print Rainbow.Joint.beyond_linear
#print Rainbow.Joint.exclusive
#print Rainbow.Joint.middle_lower
#print Rainbow.Joint.local_triple
#print Rainbow.Joint.linear_base
#print Rainbow.Joint.triple_obstruction
#print Rainbow.Joint.triple_dichotomy
#print Rainbow.Unequal.debit
#print Rainbow.Joint.static_iff
#print Rainbow.Joint.two_forests
#print Rainbow.Joint.same_set
#print Rainbow.Joint.density_tests
#print Rainbow.Joint.recovers
#print Rainbow.Joint.Three.moving
#print Rainbow.Joint.Three.strict
#print Rainbow.Tiers.Rows.extend
#print Rainbow.Tiers.extend
#print Rainbow.Tiers.finite_upper
#print Rainbow.Tiers.upper
#print Rainbow.Tiers.simultaneous
#print Rainbow.Cuts.refund
#print Rainbow.Cuts.spent
#print Rainbow.Cuts.afford
#print Rainbow.Cuts.splitCut
#print Rainbow.Cuts.star
#print Rainbow.Cuts.pull
#print Rainbow.Cuts.pullMany
#print Rainbow.Cuts.base
#print Rainbow.Cuts.emptyReady
#print Rainbow.Cuts.manyZero
#print Rainbow.Cuts.manyOne
#print Rainbow.Cuts.stepEdges
#print Rainbow.Cuts.twice
#print Rainbow.Cuts.cross
#print Rainbow.Cuts.least
#print Rainbow.Cuts.clusters
#print Rainbow.Cuts.stars
#print Rainbow.Cuts.grow
#print Rainbow.Cuts.mass_le
#print Rainbow.Cuts.total_le
#print Rainbow.Cuts.mass_spend
#print Rainbow.Cuts.stillLarge
#print Rainbow.Cuts.trim
#print Rainbow.Cuts.reserve
#print Rainbow.Cuts.exactOrder
#print Rainbow.Cuts.extend
#print Rainbow.Cuts.save
#print Rainbow.Cuts.progress
#print Rainbow.Tiers.upperSizes
#print Rainbow.Cuts.splitSize
#print Rainbow.Routes.weighted_cover
#print Rainbow.Routes.weighted_tail

run_cmd do
  let env ← getEnv
  let mut decls : Std.HashSet Name := {}
  for moduleName in env.header.moduleNames, info in env.header.moduleData do
    if (`Rainbow).isPrefixOf moduleName then
      for id in info.constNames do decls := decls.insert id
  if decls.isEmpty then throwError "Empty library"
  let action : CollectAxioms.M Unit := decls.toArray.forM CollectAxioms.collect
  let (_, state) := (action.run env).run {}
  for ax in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
      throwError "Unapproved axiom {ax}"
  logInfo m!"PASS transitive axiom audit for {decls.size} declarations, union {state.axioms}"
