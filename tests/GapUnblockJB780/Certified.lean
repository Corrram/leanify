import GapUnblockJB780.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB780.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB780 "article.tex" using GapUnblockJB780.Proofs
