#!/usr/bin/env python3
"""
Hostile / Adversarial Test Suite for Max-2-LH Beyond-Half Exact-Q Verifier.
Includes AST purity audit, all 8 exact-Q/Q[i] certificates (C00-C07),
and explicit negative tamper-rejection tests confirming impossible targets fail cleanly.
"""

import pathlib
import sys
from fractions import Fraction
import pytest

ROOT = pathlib.Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src" / "python"))

import verify_zero_float as vzf  # noqa: E402


def test_ast_zero_float_purity():
    src = ROOT / "src" / "python" / "verify_zero_float.py"
    assert vzf.ast_audit_source(src) == (0, 0, 0)


def test_c00_weight_gap_and_pi():
    res = vzf.verify_c00_weight_gap()
    assert res["status"] == "PASS"
    assert res["pi_width_lt_1e-30"] is True


def test_c01_phase_transition_s0():
    res = vzf.verify_c01_phase_transition()
    assert res["status"] == "PASS"
    assert res["beats_minus_1_over_70"] is True


def test_c02_case1_domination():
    res = vzf.verify_c02_case1_domination()
    assert res["status"] == "PASS"
    assert res["boxes_certified"] > 0


def test_c03_exact_qi_primal_states():
    res = vzf.verify_c03_primal_states()
    assert res["status"] == "PASS"
    assert res["total_matrix_checks"] == 6


def test_c04_k3_holonomy_and_4bell():
    res = vzf.verify_c04_k3_and_multiedge()
    assert res["status"] == "PASS"
    assert res["bell_completeness_verified"] is True


def test_c05_pure_lasserre2_general():
    res = vzf.certify_ratio_theorem(
        name="C05_test", d_max=Fraction(2, 3),
        c_num=15, r_num=8, hyp=17, w0=Fraction(13, 125),
        target_alpha=Fraction(5993, 10000),
    )
    assert res["status"] == "PASS"


def test_c06_pure_lasserre2_triangle_free():
    res = vzf.certify_ratio_theorem(
        name="C06_test", d_max=Fraction(4, 5),
        c_num=12, r_num=5, hyp=13, w0=Fraction(59, 500),
        target_alpha=Fraction(6067, 10000),
    )
    assert res["status"] == "PASS"


def test_c07_edmonds_blossom_general():
    res = vzf.certify_ratio_theorem(
        name="C07_test", d_max=Fraction(1, 1),
        c_num=24, r_num=7, hyp=25, w0=Fraction(119, 1000),
        target_alpha=Fraction(3071, 5000),
    )
    assert res["status"] == "PASS"


def test_c08_arbitrary_rank_pure_lasserre2():
    res = vzf.certify_arbitrary_rank_mixture(
        name="C08_test", d_max=Fraction(2, 3), q=Fraction(2, 5),
        target_alpha=Fraction(5846, 10000),
    )
    assert res["status"] == "PASS"


def test_c09_arbitrary_rank_edmonds_blossom():
    res = vzf.certify_arbitrary_rank_mixture(
        name="C09_test", d_max=Fraction(1, 1), q=Fraction(1, 4),
        target_alpha=Fraction(1211, 2000),
    )
    assert res["status"] == "PASS"


def test_hostile_tamper_impossible_target_rejected():
    """Confirm that an impossible target (0.6150 > true infimum 0.614277) MUST fail."""
    with pytest.raises(AssertionError):
        vzf.certify_ratio_theorem(
            name="TAMPER_0615", d_max=Fraction(1, 1),
            c_num=24, r_num=7, hyp=25, w0=Fraction(119, 1000),
            target_alpha=Fraction(615, 1000),
        )


def test_hostile_tamper_non_pythagorean_rejected():
    """Confirm non-Pythagorean triple is rejected."""
    with pytest.raises(AssertionError):
        vzf.certify_ratio_theorem(
            name="TAMPER_PYTH", d_max=Fraction(1, 1),
            c_num=24, r_num=8, hyp=25, w0=Fraction(119, 1000),
            target_alpha=Fraction(6, 10),
        )


def test_hostile_tamper_non_psd_matrix_rejected():
    """Confirm non-PSD 4x4 Hermitian matrix is rejected by check_psd_4x4."""
    bad = [[vzf.QI(0)] * 4 for _ in range(4)]
    bad[0][0] = vzf.QI(Fraction(1, 2))
    bad[1][1] = vzf.QI(Fraction(1, 2))
    bad[0][1] = vzf.QI(Fraction(1, 1))
    bad[1][0] = vzf.QI(Fraction(1, 1))
    with pytest.raises(AssertionError):
        vzf.check_psd_4x4(bad)
