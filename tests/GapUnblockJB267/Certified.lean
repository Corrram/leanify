import GapUnblockJB267.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB267.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB267 "article.tex" using GapUnblockJB267.Proofs
