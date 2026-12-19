import GapUnblockJB1543.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1543.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1543 "article.tex" using GapUnblockJB1543.Proofs
