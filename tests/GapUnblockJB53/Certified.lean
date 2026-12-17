import GapUnblockJB53.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB53.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB53 "article.tex" using GapUnblockJB53.Proofs
