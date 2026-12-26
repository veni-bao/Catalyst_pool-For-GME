"""Regression checks for party grouping and trace-preserving Choi convention."""
import unittest

import numpy as np

from local_channel_feasibility import (
    apply_channels_explicit,
    choi_trace_constraint,
    group_system_catalyst,
    identity_choi,
)


def projector(index: int, dimension: int) -> np.ndarray:
    state = np.zeros((dimension, dimension))
    state[index, index] = 1
    return state


class LocalChannelConventionTests(unittest.TestCase):
    def test_party_grouping_and_nonunital_local_reset(self) -> None:
        # System |101> and catalyst |011> give party-grouped |100111>.
        initial = group_system_catalyst(projector(5, 8), projector(3, 8))
        np.testing.assert_array_equal(initial, projector(39, 64))

        # A trace-and-prepare channel on A resets only the first two bits.
        reset = np.kron(projector(0, 4), np.eye(4))
        self.assertTrue(choi_trace_constraint(reset).value())
        swapped_choi = np.kron(np.eye(4), projector(0, 4))
        self.assertFalse(choi_trace_constraint(swapped_choi).value())
        result = apply_channels_explicit(initial, [reset, identity_choi(), identity_choi()])
        np.testing.assert_array_equal(result, projector(7, 64))


if __name__ == "__main__":
    unittest.main()
