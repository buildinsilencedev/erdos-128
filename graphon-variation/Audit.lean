import Derivative

set_option pp.explicit true

#print Erdos128Strip.kernelEnergy
#print Erdos128Strip.kernelHalf
#print Erdos128Strip.halfInf
#print Erdos128Variation.Profile
#print Erdos128Variation.degree
#print Erdos128Variation.LegalPrice
#print Erdos128Variation.sellPrice
#print Erdos128Variation.buyPrice
#print Erdos128Variation.insertionMeasure
#print Erdos128Variation.insertionKernel

#check Erdos128Variation.weak_profile_cluster
#print axioms Erdos128Variation.weak_profile_cluster

#check Erdos128Variation.weighted_test_tendsto
#print axioms Erdos128Variation.weighted_test_tendsto

#check Erdos128Variation.kernel_energy_tendsto
#print axioms Erdos128Variation.kernel_energy_tendsto

#check Erdos128Variation.half_value_attained
#print axioms Erdos128Variation.half_value_attained

#check Erdos128Variation.indicator_limit_L1
#print axioms Erdos128Variation.indicator_limit_L1

#check Erdos128Variation.degree_L2_tendsto
#print axioms Erdos128Variation.degree_L2_tendsto

#check Erdos128Variation.select_capacity
#print axioms Erdos128Variation.select_capacity

#check Erdos128Variation.select_on
#print axioms Erdos128Variation.select_on

#check Erdos128Variation.energy_add_profile
#print axioms Erdos128Variation.energy_add_profile

#check Erdos128Variation.energy_remove_profile
#print axioms Erdos128Variation.energy_remove_profile

#check Erdos128Variation.energy_move_remainder
#print axioms Erdos128Variation.energy_move_remainder

#check Erdos128Variation.remove_to_half
#print axioms Erdos128Variation.remove_to_half

#check Erdos128Variation.fill_to_half
#print axioms Erdos128Variation.fill_to_half

#check Erdos128Variation.moving_indicator_lower
#print axioms Erdos128Variation.moving_indicator_lower

#check Erdos128Variation.moving_fractional_lower
#print axioms Erdos128Variation.moving_fractional_lower

#check Erdos128Variation.moving_profiles_lower
#print axioms Erdos128Variation.moving_profiles_lower

#check Erdos128Variation.sell_band_room
#print axioms Erdos128Variation.sell_band_room

#check Erdos128Variation.buy_band_room
#print axioms Erdos128Variation.buy_band_room

#check Erdos128Variation.band_prices_legal
#print axioms Erdos128Variation.band_prices_legal

#check Erdos128Variation.optimal_threshold_order
#print axioms Erdos128Variation.optimal_threshold_order

#check Erdos128Variation.fixed_half_recovery
#print axioms Erdos128Variation.fixed_half_recovery

#check Erdos128Variation.insertion_probability
#print axioms Erdos128Variation.insertion_probability

#check Erdos128Variation.integral_insertion
#print axioms Erdos128Variation.integral_insertion

#check Erdos128Variation.insertion_kernel_profile
#print axioms Erdos128Variation.insertion_kernel_profile

#check Erdos128Variation.insertion_kernel_symmetric
#print axioms Erdos128Variation.insertion_kernel_symmetric

#check Erdos128Variation.insertion_triangle_free
#print axioms Erdos128Variation.insertion_triangle_free

#check Erdos128Variation.insertion_degree_old
#print axioms Erdos128Variation.insertion_degree_old

#check Erdos128Variation.insertion_degree_new
#print axioms Erdos128Variation.insertion_degree_new

#check Erdos128Variation.insertion_energy
#print axioms Erdos128Variation.insertion_energy

#check Erdos128Variation.insertion_mass_balance
#print axioms Erdos128Variation.insertion_mass_balance

#check Erdos128Variation.insertion_realize_half
#print axioms Erdos128Variation.insertion_realize_half


#print Erdos128Variation.priceScore
#print Erdos128Variation.affineScore
#print Erdos128Variation.oldQuota
#print Erdos128Variation.neighborhoodMass
#print Erdos128Variation.insertionSlope
#print Erdos128Variation.halfPrice

#check Erdos128Variation.priceScore_le_affine
#print axioms Erdos128Variation.priceScore_le_affine

#check Erdos128Variation.attained_price_box
#print axioms Erdos128Variation.attained_price_box

#check Erdos128Variation.legal_price_iff
#print axioms Erdos128Variation.legal_price_iff

#check Erdos128Variation.half_price_attained
#print axioms Erdos128Variation.half_price_attained

#check Erdos128Variation.graphon_right_first_variation
#print axioms Erdos128Variation.graphon_right_first_variation

#check Erdos128Variation.insertion_value_zero
#print axioms Erdos128Variation.insertion_value_zero

#check Erdos128Variation.graphon_has_right_derivative
#print axioms Erdos128Variation.graphon_has_right_derivative

#check Erdos128Variation.triangle_free_insertion_right_derivative
#print axioms Erdos128Variation.triangle_free_insertion_right_derivative

-- Legible statements alongside the fully explicit ones.
set_option pp.explicit false in
#check Erdos128Variation.graphon_has_right_derivative
set_option pp.explicit false in
#check Erdos128Variation.triangle_free_insertion_right_derivative
