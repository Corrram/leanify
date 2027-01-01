# Semi-cutting sets: an article by other authors, edited and certified

`original.tex` is the source of the article

> Bartłomiej Bosek, Oriol Serra, Lluís Vena, *Structural properties of semi-cutting sets*,
> [arXiv:2611.20287](https://arxiv.org/abs/2611.20287), 2026,

which its authors published under the licence
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). `article.tex` is the same article
after 17 edits that let Leanify read all its definitions and results. The edits are ours, not the
authors', and they have not reviewed them. `article.tex` and `original.tex` stay under CC BY 4.0.

The certificate covers the definitions and the results: ten lemmas, propositions and theorems.
The printed proofs argue with sequences of vertices and are read only in part, so the results are
marked *checked*: their Lean proofs are in `Proofs.lean`, not in the article.

* `reasons.json` has a reason for every edit. The comparison page shows them next to the text:

  ```
  leanify reader article.tex --original original.tex --reasons reasons.json --changes-only
  ```

* `article.leanify.md` is the report, with the Lean statement of every result.
