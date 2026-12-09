import GapDeviceZ14.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapDeviceZ14.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapDeviceZ14 "article.tex" using GapDeviceZ14.Proofs
