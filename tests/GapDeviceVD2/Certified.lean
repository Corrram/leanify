import GapDeviceVD2.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapDeviceVD2.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapDeviceVD2 "article.tex" using GapDeviceVD2.Proofs
