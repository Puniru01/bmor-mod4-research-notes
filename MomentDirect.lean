import MomentDefinitions
namespace BmorModFour.Moments
set_option maxRecDepth 10000 in
theorem direct_2 : primeQuad 2 1 = (0, 0, 0, 0) ∧ primeQuad 2 3 = (0, 0, 0, 0) := by decide +kernel
set_option maxRecDepth 10000 in
theorem direct_31 : primeQuad 31 1 = (4, 64, 1324, 31624) ∧ primeQuad 31 3 = (6, 94, 2030, 50518) := by decide +kernel
set_option maxRecDepth 10000 in
theorem direct_125 : primeQuad 125 1 = (14, 838, 68414, 6301942) ∧ primeQuad 125 3 = (15, 753, 54287, 4480497) := by decide +kernel
set_option maxRecDepth 10000 in
theorem direct_500 : primeQuad 500 1 = (44, 9964, 3139820, 1118937004) ∧ primeQuad 500 3 = (50, 11570, 3895162, 1504556810) := by decide +kernel
#print axioms direct_500
end BmorModFour.Moments
