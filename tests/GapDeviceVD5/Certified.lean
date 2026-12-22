import GapDeviceVD5.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapDeviceVD5.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapDeviceVD5 "article.tex" using GapDeviceVD5.Proofs
