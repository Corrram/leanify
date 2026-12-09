import GapDeviceZ7.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapDeviceZ7.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapDeviceZ7 "article.tex" using GapDeviceZ7.Proofs
