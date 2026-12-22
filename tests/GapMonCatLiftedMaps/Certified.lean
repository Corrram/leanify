import GapMonCatLiftedMaps.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapMonCatLiftedMaps.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapMonCatLiftedMaps "article.tex" using GapMonCatLiftedMaps.Proofs
