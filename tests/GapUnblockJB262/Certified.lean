import GapUnblockJB262.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB262.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB262 "article.tex" using GapUnblockJB262.Proofs
