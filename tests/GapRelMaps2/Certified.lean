import GapRelMaps2.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapRelMaps2.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapRelMaps2 "article.tex" using GapRelMaps2.Proofs
