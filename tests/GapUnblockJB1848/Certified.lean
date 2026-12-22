import GapUnblockJB1848.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1848.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1848 "article.tex" using GapUnblockJB1848.Proofs
