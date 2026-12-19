import GapUnblockJB1222.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1222.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1222 "article.tex" using GapUnblockJB1222.Proofs
