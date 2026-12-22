import GapDeviceVD6.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapDeviceVD6.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapDeviceVD6 "article.tex" using GapDeviceVD6.Proofs
