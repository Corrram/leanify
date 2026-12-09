import GapDeviceZ17.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapDeviceZ17.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapDeviceZ17 "article.tex" using GapDeviceZ17.Proofs
