import GapDeviceVD3.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapDeviceVD3.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapDeviceVD3 "article.tex" using GapDeviceVD3.Proofs
