import GapUnblockJB181.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB181.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB181 "article.tex" using GapUnblockJB181.Proofs
