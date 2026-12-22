import GapUnblockJB307.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB307.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB307 "article.tex" using GapUnblockJB307.Proofs
