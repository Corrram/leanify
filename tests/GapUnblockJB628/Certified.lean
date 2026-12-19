import GapUnblockJB628.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB628.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB628 "article.tex" using GapUnblockJB628.Proofs
