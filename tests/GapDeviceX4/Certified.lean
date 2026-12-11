import GapDeviceX4.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapDeviceX4.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapDeviceX4 "article.tex" using GapDeviceX4.Proofs
