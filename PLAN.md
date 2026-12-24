# План формализации

Составлен 23.12.2026. Источник: `froese.tex`. Номера теорем и формул даны по рукописи.
Математические подробности каждого этапа: `blueprint/route.md`.

## 1. Объём

| Рукопись | Теорема в `Challenge.lean` |
|---|---|
| теорема 1.1: порядок, тип, вполне регулярный рост `V̂` | `fourier_growth` |
| теорема 1.1: `θ±` — точки непрерывности | `phi_continuityAngles` |
| теорема 1.1: (1.5) | `phi_zeroCount` |
| корректность определения `D` (в рукописи — ссылка на Фрезе) | `fredholmD_wellDefined` |
| теорема 1.2: (1.6) | `fredholmD_asymptotics` |
| теорема 1.2: `n(r,θ₋,θ₊) = O(1)` | `resonance_zeroCount_bounded` |
| предел после теоремы 1.2, нарушение (1.3) | `froese_prediction_fails` |
| гипотеза Фрезе неверна | `not_froeseConjecture` |
| нули `D` и уходящие решения (в рукописи — замечание о решениях Йоста) | `fredholmD_eq_zero_iff_outgoing` |
| смысл точек непрерывности (определение из раздела 2) | `isContinuityAngle_iff` |

Не входит: замечания в конце разделов 2 и 3, теорема Левина о существовании углового
распределения, тождество `u(H_V−k²)⁻¹v = I−(I+K(k))⁻¹`, связывающее нули `D` с полюсами
резольвенты. Последнее прямо оговорено в docstring и в `formalization.yaml`.

Три последние строки таблицы добавлены 23.12.2026 по решению пользователя, чтобы формулировки
выдержали редакционную проверку Palomar.

## 2. Решения о формулировках

1. `D(k)` определён рядом Фредгольма. В Mathlib нет ядерных операторов и определителя
   Фредгольма, а для ядра `K` ряд — классическое определение той же величины.
2. Нули считаются в `ℕ∞` суммой `analyticOrderAt`. Эта функция равна нулю там, где `F` не
   аналитична, поэтому аналитичность утверждается отдельно (`fredholmD_wellDefined`,
   `phi_zeroCount`).
3. Точка непрерывности углового распределения определена через верхнюю плотность нулей в малых
   секторах. Если предельная мера существует, это равносильно отсутствию атома. Так не нужна
   теорема Левина.
4. Индикатор определён через `ENNReal.log`, чтобы было `log 0 = −∞` (в Mathlib `Real.log 0 = 0`).

5. `FroeseConjecture` — гипотеза 1.2 Фрезе в счётной форме (1.3), как в гипотезе 1.8 Бэкуса.
   Сверено с обеими статьями 23.12.2026. Ограничения (вещественный `V`, нормальный тип, нижняя
   полуплоскость, точки непрерывности) только ослабляют гипотезу и усиливают её отрицание.
6. При `Im k < 0` условие `f ~ e^{ikx}` не определяет решение: можно добавить убывающее решение.
   Поэтому в `IsOutgoing` погрешность сверхэкспоненциально мала.

Все формулировки доказаны без изменения смысла.

## 3. Этапы

Порядок выбран так, чтобы самый рискованный участок (этапы 2–4) шёл первым. Этапы 6–8 от
этапов 2–5 не зависят.

| Этап | Модули (ориентировочно) | Результат |
|---|---|---|
| 0 | `Defs` | проверка формулировок: суммируемость в `ℕ∞`, простые примеры для `zeroCount` и `sector`, сверка с рукописью |
| 1 | `Potential` | `\|V\| ≤ e^{-x²}`, чётность, интегрируемость `e^{a\|x\|}V`, формула (2.2) для `V̂` |
| 2 | `SortedDet`, `FredholmSeries` | определитель упорядоченного ядра, сходимость и аналитичность ряда, `fredholmD_wellDefined` |
| 3 | `Jost`, `JostDet` | решение Йоста через уравнение Вольтерры, `D = 1 − (1/2λ)∫V m`, вронскиан `w = 2λD`, целая `w`, `fredholmD_eq_zero_iff_outgoing` |
| 4 | `LippmannSchwinger`, `RankTwo` | функция `ψ`, числа `A` и `B`, формула (3.2) |
| 5 | `Amplitude`, `Quadratic`, `DetAsymptotics` | леммы 3.1 и 3.2, `fredholmD_asymptotics`, `resonance_zeroCount_bounded` |
| 6 | `ZeroCount`, `CosEquation` | нули (2.3): локализация, единственность и простота в каждом круге |
| 7 | `PhiZeros`, `ContinuityAngle` | `phi_zeroCount`, `phi_continuityAngles`, `isContinuityAngle_iff` |
| 8 | `ExpSum`, `Growth` | лемма 2.1 при `m = 2`, `fourier_growth` |
| 9 | `Main`, `Conjecture` | `froese_prediction_fails`, `not_froeseConjecture`, `Solution.lean` без `pending` |
| 10 | — | подготовка к подаче (раздел 4) |

## 4. Подготовка к подаче

- Перечитать действующие
  [правила](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md) и
  [шаблон](https://github.com/PalomarRegistry/PalomarTemplate); этот репозиторий сверен с ними
  23.12.2026.
- `python3 scripts/generate-statements.py --final --check` — нет `pending`.
- `python3 scripts/check-lean-sources.py`, `scripts/check-project.sh`,
  `scripts/verify-comparator.sh`, `ruby scripts/validate-formalization.rb`.
- `docbuild`: сборка документации (`cd docbuild && lake build Froese:docs`). doc-gen4 видит только
  модули, достижимые из `Froese.lean`; полноту этого списка проверяет `check-project.sh`.
- Сверить каждую формулировку `Challenge.lean` с рукописью ещё раз, свежим взглядом.
- Заполнить `formalization.yaml` окончательно: объём, расхождения, модели, `alignment`; обновить
  README и `project.description`.
- Проверить, что `Challenge.lean` короче 300 строк и 32 КиБ (порог предупреждения Palomar).

## 5. Вопросы к пользователю

Открытых вопросов нет.

## 6. Состояние

| Этап | Состояние | Коммит, примечания |
|---|---|---|
| настройка репозитория | готово | каркас собирается, 10 формулировок в `pending` |
| 0 | готово | `Froese/ZeroCount.lean`; `zeroCount` не имеет ложных значений, пример с сектором |
| 1 | готово | `Froese/Potential.lean`; (2.2) — `fourierC_pot` |
| 2 | готово | `SymmetricIntegral`, `SortedDet`, `FredholmSeries`, `HolomorphicIntegral`, `DetAnalytic`; `fredholmD_wellDefined`, `fredholmD_eq_jost` |
| 3 | готово | `Volterra`, `Jost`, `FredholmSeries`, `OutgoingTails`, `Outgoing`; `fredholmD_eq_zero_iff_outgoing` |
| 4 | готово | `Scattering`, `Born`; вместо (3.2) — `fredholmD_mul_neg`: `D(k)D(−k) = 1 − β²` |
| 5 | готово | `QuadraticTerm`, `QuadraticAsymptotics`, `DetAsymptotics`, `Resonances`; `fredholmD_asymptotics`, `resonance_zeroCount_bounded` |
| 6 | готово | `CosEquation`, `CosRoots`; вместо Руше — теорема об обратной функции для `e^w sin 2w` |
| 7 | готово | `PhiZeros`, `PhiCount`, `PhiContinuity`, `ContinuityAngle`, `Main`; `phi_zeroCount`, `phi_continuityAngles`, `isContinuityAngle_iff`, `froese_prediction_fails` |
| 8 | готово | `FourierBounds`, `Growth`; `fourier_growth` |
| 9 | готово | `Solution.lean` без `pending`; `not_froeseConjecture` |
| 10 | готово | проверки раздела 4 пройдены, документация собрана; репозиторий опубликован (`gubkinpavel/froese-counterexample`); подача в Palomar — только по запросу пользователя |

## 7. Журнал решений

1. 23.12.2026. Взят стабильный Lean `v4.37.1`, как в шаблоне Palomar. Соседние проекты
   используют `v4.37.0-rc1`; код из них не нужен.
2. 23.12.2026. Формула (3.2) доказывается через решения Йоста, а не через ядерные операторы.
3. 23.12.2026. Решение пользователя: в объём добавлены `not_froeseConjecture`,
   `fredholmD_eq_zero_iff_outgoing` и `isContinuityAngle_iff`.
4. 23.12.2026. Решения пользователя: рукопись (`froese.tex`, `froese.pdf`) распространяется под
   Apache-2.0, как и весь репозиторий (файл `NOTICE`); единственный автор — Pavel Gubkin.
5. 23.12.2026. Отличия доказательства от первоначального маршрута перечислены в начале
   `blueprint/route.md`. Вместо (3.2) доказано `D(k)D(−k) = 1 − β²`.
6. 23.12.2026. `ampA` и `gam` определены как модуль и минус аргумент `√(π/c)`; явные значения
   `A₀`, `γ` из рукописи для формулировок не нужны.
7. 23.12.2026. В docstring `zeroCount` добавлено, что порядок равен нулю и там, где функция не
   аналитична. Сами формулировки не менялись.
8. 23.12.2026. В `review.status` указано `unchecked`: сверку формулировок с рукописью делал
   только ИИ-агент.
9. 23.12.2026. Добавлен корневой модуль `Froese.lean`: без него doc-gen4 завершался успешно, но
   не документировал ни одного файла проекта.
10. 24.12.2026. Пользователь убрал из рукописи подраздел «Idea of the proof»; по его просьбе в
   AI Disclosure добавлена фраза о формализации. Формулировки теорем не менялись.
11. 24.12.2026. По запросу пользователя создан публичный репозиторий
   <https://github.com/gubkinpavel/froese-counterexample>, ветка `main` отправлена.
